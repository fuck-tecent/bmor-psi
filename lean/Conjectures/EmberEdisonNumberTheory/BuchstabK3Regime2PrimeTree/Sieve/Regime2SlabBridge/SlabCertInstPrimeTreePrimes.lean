import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeCertificates

namespace BuchstabSwitching.SieveInst

open PrimeTable PrimeTreeCertificates

private def primeTableRow00Parts : List (List ℕ) :=
  [chunk00Part0, chunk00Part1, chunk00Part2, chunk00Part3, chunk00Part4, chunk00Part5]

private lemma primeTableRow00Parts_flatten :
    primeTableRow00Parts.flatten = chunk00 := by
  simp only [primeTableRow00Parts, chunk00, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow01Parts : List (List ℕ) :=
  [chunk01Part0, chunk01Part1, chunk01Part2, chunk01Part3, chunk01Part4]

private lemma primeTableRow01Parts_flatten :
    primeTableRow01Parts.flatten = chunk01 := by
  simp only [primeTableRow01Parts, chunk01, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow02Parts : List (List ℕ) :=
  [chunk02Part0, chunk02Part1, chunk02Part2, chunk02Part3, chunk02Part4]

private lemma primeTableRow02Parts_flatten :
    primeTableRow02Parts.flatten = chunk02 := by
  simp only [primeTableRow02Parts, chunk02, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow03Parts : List (List ℕ) :=
  [chunk03Part0, chunk03Part1, chunk03Part2, chunk03Part3, chunk03Part4, chunk03Part5]

private lemma primeTableRow03Parts_flatten :
    primeTableRow03Parts.flatten = chunk03 := by
  simp only [primeTableRow03Parts, chunk03, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow04Parts : List (List ℕ) :=
  [chunk04Part0, chunk04Part1, chunk04Part2, chunk04Part3, chunk04Part4]

private lemma primeTableRow04Parts_flatten :
    primeTableRow04Parts.flatten = chunk04 := by
  simp only [primeTableRow04Parts, chunk04, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRows00To04Parts : List (List ℕ) :=
  primeTableRow00Parts ++ (primeTableRow01Parts ++ (primeTableRow02Parts ++ (primeTableRow03Parts ++ primeTableRow04Parts)))

private lemma primeTableRows00To04Parts_flatten :
    primeTableRows00To04Parts.flatten = chunks00To04.flatten := by
  simp only [primeTableRows00To04Parts, List.flatten_append, primeTableRow00Parts_flatten, primeTableRow01Parts_flatten, primeTableRow02Parts_flatten, primeTableRow03Parts_flatten, primeTableRow04Parts_flatten,
    chunks00To04, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

private def primeTableRow05Parts : List (List ℕ) :=
  [chunk05Part0, chunk05Part1, chunk05Part2, chunk05Part3]

private lemma primeTableRow05Parts_flatten :
    primeTableRow05Parts.flatten = chunk05 := by
  simp only [primeTableRow05Parts, chunk05, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow06Parts : List (List ℕ) :=
  [chunk06Part0, chunk06Part1, chunk06Part2, chunk06Part3, chunk06Part4]

private lemma primeTableRow06Parts_flatten :
    primeTableRow06Parts.flatten = chunk06 := by
  simp only [primeTableRow06Parts, chunk06, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow07Parts : List (List ℕ) :=
  [chunk07Part0, chunk07Part1, chunk07Part2, chunk07Part3, chunk07Part4, chunk07Part5]

private lemma primeTableRow07Parts_flatten :
    primeTableRow07Parts.flatten = chunk07 := by
  simp only [primeTableRow07Parts, chunk07, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow08Parts : List (List ℕ) :=
  [chunk08Part0, chunk08Part1, chunk08Part2, chunk08Part3, chunk08Part4]

private lemma primeTableRow08Parts_flatten :
    primeTableRow08Parts.flatten = chunk08 := by
  simp only [primeTableRow08Parts, chunk08, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow09Parts : List (List ℕ) :=
  [chunk09Part0, chunk09Part1, chunk09Part2, chunk09Part3, chunk09Part4]

private lemma primeTableRow09Parts_flatten :
    primeTableRow09Parts.flatten = chunk09 := by
  simp only [primeTableRow09Parts, chunk09, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRows05To09Parts : List (List ℕ) :=
  primeTableRow05Parts ++ (primeTableRow06Parts ++ (primeTableRow07Parts ++ (primeTableRow08Parts ++ primeTableRow09Parts)))

private lemma primeTableRows05To09Parts_flatten :
    primeTableRows05To09Parts.flatten = chunks05To09.flatten := by
  simp only [primeTableRows05To09Parts, List.flatten_append, primeTableRow05Parts_flatten, primeTableRow06Parts_flatten, primeTableRow07Parts_flatten, primeTableRow08Parts_flatten, primeTableRow09Parts_flatten,
    chunks05To09, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

private def primeTableRow10Parts : List (List ℕ) :=
  [chunk10Part0, chunk10Part1, chunk10Part2, chunk10Part3, chunk10Part4, chunk10Part5]

private lemma primeTableRow10Parts_flatten :
    primeTableRow10Parts.flatten = chunk10 := by
  simp only [primeTableRow10Parts, chunk10, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow11Parts : List (List ℕ) :=
  [chunk11Part0, chunk11Part1, chunk11Part2, chunk11Part3, chunk11Part4]

private lemma primeTableRow11Parts_flatten :
    primeTableRow11Parts.flatten = chunk11 := by
  simp only [primeTableRow11Parts, chunk11, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow12Parts : List (List ℕ) :=
  [chunk12Part0, chunk12Part1, chunk12Part2, chunk12Part3, chunk12Part4]

private lemma primeTableRow12Parts_flatten :
    primeTableRow12Parts.flatten = chunk12 := by
  simp only [primeTableRow12Parts, chunk12, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow13Parts : List (List ℕ) :=
  [chunk13Part0, chunk13Part1, chunk13Part2, chunk13Part3, chunk13Part4]

private lemma primeTableRow13Parts_flatten :
    primeTableRow13Parts.flatten = chunk13 := by
  simp only [primeTableRow13Parts, chunk13, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow14Parts : List (List ℕ) :=
  [chunk14Part0, chunk14Part1, chunk14Part2, chunk14Part3, chunk14Part4, chunk14Part5]

private lemma primeTableRow14Parts_flatten :
    primeTableRow14Parts.flatten = chunk14 := by
  simp only [primeTableRow14Parts, chunk14, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRows10To14Parts : List (List ℕ) :=
  primeTableRow10Parts ++ (primeTableRow11Parts ++ (primeTableRow12Parts ++ (primeTableRow13Parts ++ primeTableRow14Parts)))

private lemma primeTableRows10To14Parts_flatten :
    primeTableRows10To14Parts.flatten = chunks10To14.flatten := by
  simp only [primeTableRows10To14Parts, List.flatten_append, primeTableRow10Parts_flatten, primeTableRow11Parts_flatten, primeTableRow12Parts_flatten, primeTableRow13Parts_flatten, primeTableRow14Parts_flatten,
    chunks10To14, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

private def primeTableRow15Parts : List (List ℕ) :=
  [chunk15Part0, chunk15Part1, chunk15Part2, chunk15Part3, chunk15Part4]

private lemma primeTableRow15Parts_flatten :
    primeTableRow15Parts.flatten = chunk15 := by
  simp only [primeTableRow15Parts, chunk15, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow16Parts : List (List ℕ) :=
  [chunk16Part0, chunk16Part1, chunk16Part2, chunk16Part3, chunk16Part4]

private lemma primeTableRow16Parts_flatten :
    primeTableRow16Parts.flatten = chunk16 := by
  simp only [primeTableRow16Parts, chunk16, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow17Parts : List (List ℕ) :=
  [chunk17Part0, chunk17Part1, chunk17Part2, chunk17Part3, chunk17Part4, chunk17Part5]

private lemma primeTableRow17Parts_flatten :
    primeTableRow17Parts.flatten = chunk17 := by
  simp only [primeTableRow17Parts, chunk17, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow18Parts : List (List ℕ) :=
  [chunk18Part0, chunk18Part1, chunk18Part2, chunk18Part3, chunk18Part4]

private lemma primeTableRow18Parts_flatten :
    primeTableRow18Parts.flatten = chunk18 := by
  simp only [primeTableRow18Parts, chunk18, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow19Parts : List (List ℕ) :=
  [chunk19Part0, chunk19Part1, chunk19Part2, chunk19Part3, chunk19Part4]

private lemma primeTableRow19Parts_flatten :
    primeTableRow19Parts.flatten = chunk19 := by
  simp only [primeTableRow19Parts, chunk19, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRows15To19Parts : List (List ℕ) :=
  primeTableRow15Parts ++ (primeTableRow16Parts ++ (primeTableRow17Parts ++ (primeTableRow18Parts ++ primeTableRow19Parts)))

private lemma primeTableRows15To19Parts_flatten :
    primeTableRows15To19Parts.flatten = chunks15To19.flatten := by
  simp only [primeTableRows15To19Parts, List.flatten_append, primeTableRow15Parts_flatten, primeTableRow16Parts_flatten, primeTableRow17Parts_flatten, primeTableRow18Parts_flatten, primeTableRow19Parts_flatten,
    chunks15To19, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

private def primeTableRow20Parts : List (List ℕ) :=
  [chunk20Part0, chunk20Part1, chunk20Part2, chunk20Part3, chunk20Part4, chunk20Part5]

private lemma primeTableRow20Parts_flatten :
    primeTableRow20Parts.flatten = chunk20 := by
  simp only [primeTableRow20Parts, chunk20, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow21Parts : List (List ℕ) :=
  [chunk21Part0, chunk21Part1, chunk21Part2, chunk21Part3]

private lemma primeTableRow21Parts_flatten :
    primeTableRow21Parts.flatten = chunk21 := by
  simp only [primeTableRow21Parts, chunk21, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow22Parts : List (List ℕ) :=
  [chunk22Part0, chunk22Part1, chunk22Part2, chunk22Part3, chunk22Part4]

private lemma primeTableRow22Parts_flatten :
    primeTableRow22Parts.flatten = chunk22 := by
  simp only [primeTableRow22Parts, chunk22, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow23Parts : List (List ℕ) :=
  [chunk23Part0, chunk23Part1, chunk23Part2, chunk23Part3, chunk23Part4]

private lemma primeTableRow23Parts_flatten :
    primeTableRow23Parts.flatten = chunk23 := by
  simp only [primeTableRow23Parts, chunk23, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow24Parts : List (List ℕ) :=
  [chunk24Part0, chunk24Part1, chunk24Part2, chunk24Part3, chunk24Part4, chunk24Part5]

private lemma primeTableRow24Parts_flatten :
    primeTableRow24Parts.flatten = chunk24 := by
  simp only [primeTableRow24Parts, chunk24, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRows20To24Parts : List (List ℕ) :=
  primeTableRow20Parts ++ (primeTableRow21Parts ++ (primeTableRow22Parts ++ (primeTableRow23Parts ++ primeTableRow24Parts)))

private lemma primeTableRows20To24Parts_flatten :
    primeTableRows20To24Parts.flatten = chunks20To24.flatten := by
  simp only [primeTableRows20To24Parts, List.flatten_append, primeTableRow20Parts_flatten, primeTableRow21Parts_flatten, primeTableRow22Parts_flatten, primeTableRow23Parts_flatten, primeTableRow24Parts_flatten,
    chunks20To24, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

private def primeTableRow25Parts : List (List ℕ) :=
  [chunk25Part0, chunk25Part1, chunk25Part2, chunk25Part3, chunk25Part4]

private lemma primeTableRow25Parts_flatten :
    primeTableRow25Parts.flatten = chunk25 := by
  simp only [primeTableRow25Parts, chunk25, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow26Parts : List (List ℕ) :=
  [chunk26Part0, chunk26Part1, chunk26Part2, chunk26Part3, chunk26Part4]

private lemma primeTableRow26Parts_flatten :
    primeTableRow26Parts.flatten = chunk26 := by
  simp only [primeTableRow26Parts, chunk26, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow27Parts : List (List ℕ) :=
  [chunk27Part0, chunk27Part1, chunk27Part2, chunk27Part3, chunk27Part4, chunk27Part5]

private lemma primeTableRow27Parts_flatten :
    primeTableRow27Parts.flatten = chunk27 := by
  simp only [primeTableRow27Parts, chunk27, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow28Parts : List (List ℕ) :=
  [chunk28Part0, chunk28Part1, chunk28Part2, chunk28Part3, chunk28Part4]

private lemma primeTableRow28Parts_flatten :
    primeTableRow28Parts.flatten = chunk28 := by
  simp only [primeTableRow28Parts, chunk28, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow29Parts : List (List ℕ) :=
  [chunk29Part0, chunk29Part1, chunk29Part2, chunk29Part3, chunk29Part4]

private lemma primeTableRow29Parts_flatten :
    primeTableRow29Parts.flatten = chunk29 := by
  simp only [primeTableRow29Parts, chunk29, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRows25To29Parts : List (List ℕ) :=
  primeTableRow25Parts ++ (primeTableRow26Parts ++ (primeTableRow27Parts ++ (primeTableRow28Parts ++ primeTableRow29Parts)))

private lemma primeTableRows25To29Parts_flatten :
    primeTableRows25To29Parts.flatten = chunks25To29.flatten := by
  simp only [primeTableRows25To29Parts, List.flatten_append, primeTableRow25Parts_flatten, primeTableRow26Parts_flatten, primeTableRow27Parts_flatten, primeTableRow28Parts_flatten, primeTableRow29Parts_flatten,
    chunks25To29, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

private def primeTableRow30Parts : List (List ℕ) :=
  [chunk30Part0, chunk30Part1, chunk30Part2, chunk30Part3, chunk30Part4, chunk30Part5]

private lemma primeTableRow30Parts_flatten :
    primeTableRow30Parts.flatten = chunk30 := by
  simp only [primeTableRow30Parts, chunk30, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow31Parts : List (List ℕ) :=
  [chunk31Part0, chunk31Part1, chunk31Part2, chunk31Part3, chunk31Part4]

private lemma primeTableRow31Parts_flatten :
    primeTableRow31Parts.flatten = chunk31 := by
  simp only [primeTableRow31Parts, chunk31, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow32Parts : List (List ℕ) :=
  [chunk32Part0, chunk32Part1, chunk32Part2, chunk32Part3, chunk32Part4]

private lemma primeTableRow32Parts_flatten :
    primeTableRow32Parts.flatten = chunk32 := by
  simp only [primeTableRow32Parts, chunk32, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow33Parts : List (List ℕ) :=
  [chunk33Part0, chunk33Part1, chunk33Part2, chunk33Part3]

private lemma primeTableRow33Parts_flatten :
    primeTableRow33Parts.flatten = chunk33 := by
  simp only [primeTableRow33Parts, chunk33, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow34Parts : List (List ℕ) :=
  [chunk34Part0, chunk34Part1, chunk34Part2, chunk34Part3, chunk34Part4, chunk34Part5]

private lemma primeTableRow34Parts_flatten :
    primeTableRow34Parts.flatten = chunk34 := by
  simp only [primeTableRow34Parts, chunk34, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRows30To34Parts : List (List ℕ) :=
  primeTableRow30Parts ++ (primeTableRow31Parts ++ (primeTableRow32Parts ++ (primeTableRow33Parts ++ primeTableRow34Parts)))

private lemma primeTableRows30To34Parts_flatten :
    primeTableRows30To34Parts.flatten = chunks30To34.flatten := by
  simp only [primeTableRows30To34Parts, List.flatten_append, primeTableRow30Parts_flatten, primeTableRow31Parts_flatten, primeTableRow32Parts_flatten, primeTableRow33Parts_flatten, primeTableRow34Parts_flatten,
    chunks30To34, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

private def primeTableRow35Parts : List (List ℕ) :=
  [chunk35Part0, chunk35Part1, chunk35Part2, chunk35Part3, chunk35Part4]

private lemma primeTableRow35Parts_flatten :
    primeTableRow35Parts.flatten = chunk35 := by
  simp only [primeTableRow35Parts, chunk35, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow36Parts : List (List ℕ) :=
  [chunk36Part0, chunk36Part1, chunk36Part2, chunk36Part3, chunk36Part4]

private lemma primeTableRow36Parts_flatten :
    primeTableRow36Parts.flatten = chunk36 := by
  simp only [primeTableRow36Parts, chunk36, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow37Parts : List (List ℕ) :=
  [chunk37Part0, chunk37Part1, chunk37Part2, chunk37Part3, chunk37Part4, chunk37Part5]

private lemma primeTableRow37Parts_flatten :
    primeTableRow37Parts.flatten = chunk37 := by
  simp only [primeTableRow37Parts, chunk37, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow38Parts : List (List ℕ) :=
  [chunk38Part0, chunk38Part1, chunk38Part2, chunk38Part3, chunk38Part4]

private lemma primeTableRow38Parts_flatten :
    primeTableRow38Parts.flatten = chunk38 := by
  simp only [primeTableRow38Parts, chunk38, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow39Parts : List (List ℕ) :=
  [chunk39Part0, chunk39Part1, chunk39Part2, chunk39Part3, chunk39Part4]

private lemma primeTableRow39Parts_flatten :
    primeTableRow39Parts.flatten = chunk39 := by
  simp only [primeTableRow39Parts, chunk39, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRows35To39Parts : List (List ℕ) :=
  primeTableRow35Parts ++ (primeTableRow36Parts ++ (primeTableRow37Parts ++ (primeTableRow38Parts ++ primeTableRow39Parts)))

private lemma primeTableRows35To39Parts_flatten :
    primeTableRows35To39Parts.flatten = chunks35To39.flatten := by
  simp only [primeTableRows35To39Parts, List.flatten_append, primeTableRow35Parts_flatten, primeTableRow36Parts_flatten, primeTableRow37Parts_flatten, primeTableRow38Parts_flatten, primeTableRow39Parts_flatten,
    chunks35To39, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

private def primeTableRow40Parts : List (List ℕ) :=
  [chunk40Part0, chunk40Part1, chunk40Part2, chunk40Part3, chunk40Part4, chunk40Part5]

private lemma primeTableRow40Parts_flatten :
    primeTableRow40Parts.flatten = chunk40 := by
  simp only [primeTableRow40Parts, chunk40, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow41Parts : List (List ℕ) :=
  [chunk41Part0, chunk41Part1, chunk41Part2, chunk41Part3, chunk41Part4]

private lemma primeTableRow41Parts_flatten :
    primeTableRow41Parts.flatten = chunk41 := by
  simp only [primeTableRow41Parts, chunk41, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow42Parts : List (List ℕ) :=
  [chunk42Part0, chunk42Part1, chunk42Part2, chunk42Part3, chunk42Part4]

private lemma primeTableRow42Parts_flatten :
    primeTableRow42Parts.flatten = chunk42 := by
  simp only [primeTableRow42Parts, chunk42, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow43Parts : List (List ℕ) :=
  [chunk43Part0, chunk43Part1, chunk43Part2, chunk43Part3, chunk43Part4, chunk43Part5]

private lemma primeTableRow43Parts_flatten :
    primeTableRow43Parts.flatten = chunk43 := by
  simp only [primeTableRow43Parts, chunk43, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow44Parts : List (List ℕ) :=
  [chunk44Part0, chunk44Part1, chunk44Part2, chunk44Part3]

private lemma primeTableRow44Parts_flatten :
    primeTableRow44Parts.flatten = chunk44 := by
  simp only [primeTableRow44Parts, chunk44, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRows40To44Parts : List (List ℕ) :=
  primeTableRow40Parts ++ (primeTableRow41Parts ++ (primeTableRow42Parts ++ (primeTableRow43Parts ++ primeTableRow44Parts)))

private lemma primeTableRows40To44Parts_flatten :
    primeTableRows40To44Parts.flatten = chunks40To44.flatten := by
  simp only [primeTableRows40To44Parts, List.flatten_append, primeTableRow40Parts_flatten, primeTableRow41Parts_flatten, primeTableRow42Parts_flatten, primeTableRow43Parts_flatten, primeTableRow44Parts_flatten,
    chunks40To44, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

private def primeTableRow45Parts : List (List ℕ) :=
  [chunk45Part0, chunk45Part1, chunk45Part2, chunk45Part3, chunk45Part4]

private lemma primeTableRow45Parts_flatten :
    primeTableRow45Parts.flatten = chunk45 := by
  simp only [primeTableRow45Parts, chunk45, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow46Parts : List (List ℕ) :=
  [chunk46Part0, chunk46Part1, chunk46Part2, chunk46Part3, chunk46Part4]

private lemma primeTableRow46Parts_flatten :
    primeTableRow46Parts.flatten = chunk46 := by
  simp only [primeTableRow46Parts, chunk46, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow47Parts : List (List ℕ) :=
  [chunk47Part0, chunk47Part1, chunk47Part2, chunk47Part3, chunk47Part4, chunk47Part5]

private lemma primeTableRow47Parts_flatten :
    primeTableRow47Parts.flatten = chunk47 := by
  simp only [primeTableRow47Parts, chunk47, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow48Parts : List (List ℕ) :=
  [chunk48Part0, chunk48Part1, chunk48Part2, chunk48Part3, chunk48Part4]

private lemma primeTableRow48Parts_flatten :
    primeTableRow48Parts.flatten = chunk48 := by
  simp only [primeTableRow48Parts, chunk48, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRow49Parts : List (List ℕ) :=
  [chunk49Part0, chunk49Part1]

private lemma primeTableRow49Parts_flatten :
    primeTableRow49Parts.flatten = chunk49 := by
  simp only [primeTableRow49Parts, chunk49, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private def primeTableRows45To49Parts : List (List ℕ) :=
  primeTableRow45Parts ++ (primeTableRow46Parts ++ (primeTableRow47Parts ++ (primeTableRow48Parts ++ primeTableRow49Parts)))

private lemma primeTableRows45To49Parts_flatten :
    primeTableRows45To49Parts.flatten = chunks45To49.flatten := by
  simp only [primeTableRows45To49Parts, List.flatten_append, primeTableRow45Parts_flatten, primeTableRow46Parts_flatten, primeTableRow47Parts_flatten, primeTableRow48Parts_flatten, primeTableRow49Parts_flatten,
    chunks45To49, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

private def primeTableParts : List (List ℕ) :=
  primeTableRows00To04Parts ++
  primeTableRows05To09Parts ++
  primeTableRows10To14Parts ++
  primeTableRows15To19Parts ++
  primeTableRows20To24Parts ++
  primeTableRows25To29Parts ++
  primeTableRows30To34Parts ++
  primeTableRows35To39Parts ++
  primeTableRows40To44Parts ++
  primeTableRows45To49Parts

private lemma primeTableParts_flatten : primeTableParts.flatten = primesLt27000 := by
  simp only [primeTableParts, primesLt27000, primeChunks, List.flatten_append, List.append_assoc,
    primeTableRows00To04Parts_flatten, primeTableRows05To09Parts_flatten, primeTableRows10To14Parts_flatten,
    primeTableRows15To19Parts_flatten, primeTableRows20To24Parts_flatten, primeTableRows25To29Parts_flatten,
    primeTableRows30To34Parts_flatten, primeTableRows35To39Parts_flatten, primeTableRows40To44Parts_flatten,
    primeTableRows45To49Parts_flatten]

set_option maxRecDepth 4000 in
private lemma primeTableParts_eq :
    primeTableParts = chunk00Part0 :: oddPrimeTreePrimeParts := rfl

lemma oddPrimeTree_primes_eq : (treeFlatten oddPrimeTree).map (·.p) = oddPrimesLt27000 := by
  have h : 2 :: oddPrimeTreePrimeParts.flatten = 2 :: oddPrimesLt27000 := calc
    2 :: oddPrimeTreePrimeParts.flatten = (chunk00Part0 :: oddPrimeTreePrimeParts).flatten := rfl
    _ = primeTableParts.flatten := congrArg List.flatten primeTableParts_eq.symm
    _ = primesLt27000 := primeTableParts_flatten
    _ = 2 :: oddPrimesLt27000 := oddPrimesLt27000_cons
  exact oddPrimeTree_primes.trans (List.cons.inj h).2

end BuchstabSwitching.SieveInst
