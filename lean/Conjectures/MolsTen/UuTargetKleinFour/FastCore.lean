import Conjectures.MolsTen.UuTargetKleinFour.Compute
import Conjectures.MolsTen.UuTargetKleinFour.OptGate
import Conjectures.MolsTen.UuTargetKleinFour.Speed
import Conjectures.MolsTen.UuTargetKleinFour.CarrierFormula
import Conjectures.MolsTen.UuTargetKleinFour.Indices
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

-- Check the compressed index against the enumerator, including all empty rows.
namespace KTen.Batch.IndexCache

private def firstData : Nat :=
  0x6a32d94c9e4b238fc5e2b1384bfdfafb74b8dc2df6db65aad368b3d9abb54a5d268d409e4d2673294c8a3f1c8dc4a230f87432150983405fcfc7dbe1ecf077bb5d8ea74b9dccde6eb71b0d76ab51a6cf60b017eb4582bd5ca552289429f4f271368e411f0f2763a9c8e270379b8c45e2d160ae4e2592892472291084411f8cc642f13898401e0c8602e150984816060200c0400
private def offsetData : Nat :=
  0x88fa21c85da11b82aa05f7f3df717d01ec97a79e837779d4c7531d467495d1f73d5cd972e5ca67159c477031c0c6dc1b4f6b65a45671198e66298f861d18716195860611d83660d97915c2966b57a557f551d4c252f942f4f153404ba52b64a251df453d0a7403cf773bcce6c37bcdae3580d2933a8cbc31a0c363024bcd2cb0a962a48a7527c497325cc8ce21287ab1c6c68f184459014504ec13684ce12ac48d122046e10683d20f043c10ee83b40e803900e4033a0b9429a095024207dc1c2063414d04700f303340a4024808201d806a015804e00e803200c001c002000000000000000000
private def likeData : Nat :=
  0x2813d9d4d5f0f67133196ca64ad1649447a310e841e0ec74391a8c05a28100783015088381006ae566b156aad4ea550a7d36993a9b4d6673298cc25f2e95caa4f2690c823f1c8d46631178b456290e864261105813fdf6fa7c3d9e8f3793c5d2e873395c6e27037dbadb6cb55a4d067b399acc65b2992c561af578ba5bad564b157ab958aa54aa14ea6492411e8b4421d0c854220902803f9f8fa7b3d1e0ee74399c4e06d361acd4693419cc8632e970b4582b154a85329144a035178b85a2b148a04c251208c44211007c3c1d0e06c24110803c1c0d05828120803818080301006a929914823f1c8dc6a2d1489c2a0f067dbd9ead16833998ca64b218ec3612fd64ae5523d0e8642a1104813f9f8f8793b1d4e46f371a8d26632978b057289409e371b0bc5c2c158a852271309046220f8783a1c0d0482210078381a0c058240e06028100401004b6592893c96411e8ec6a331489c320f06803f9f0f67ab79b8da6c35daccb6532590c761b097ebd5b2d166ae562ad549348a3d1c8d462110681401fcfc7c3b1d4e06f371a8d06733194c4612d164b05729948a250278dc6c34198c8622c158a85227130904622108803c1c0d86832170a850260b05024100703014060200802a9299147e391b89c2a0f067c3d5accc65b2590c7612fd68ae47a310882409fcfc7c3b1d4e46f37198ca6230968ae4f1a0cc6431160ac54291389846221007c3a1b0d06430170b054281305024100702810060100572b759ac55aab53a853e9b4c9ccde5b2c93c9a49238f47635198c45e2d158a43a13088240e04fe7dbe1ecf171385bcdc6cb61aed66a34da0cc65b2992c55eaf172b85bad164ae562a94c9348a3d1c8d46229128741a05007f3f1f4f67a3c1dce270369b0d66a349a0ce6431980be5d2e168b0562a950a652289406a33190c05e2e168984a241188842200f8783a1c0d86430170b0542812088401e0e06810060200cb2512591c7635168a44e1507833edecf56e369aed469b4198ca64b218ebf5a2cd64ae5524d228f47235188a44a1d06813f9f8f879391bcdc6a34998ca6230978b057289409e34198c8622f1709c4c24118883e1e0e87034180b8582a1309044200f07034180401004013a9acca53228e46e0cf67ab3194c8612fd68b2572310e84409f0ea6f37188bc582b8d4602d140943c1a0c0542611070300c050200802009ccde512792c823d1d8d46629138641e0d007f3edf0f571379b4d86b351a6d065b2590c762b0d84bf5b2d166b2572b1569347a39188a44a1d088340a00fe7c3d9e4f0763a9d0e670379b8da653218cc4613017cbc5d2e168b2572b0dc6c351a0c86230178b85a2c158a8502713094401c0d86832150a04c241007034180b050241005018040135994a6451c8dc19eacc65b217eb4592b91887409f0ea6f37188bc57180b45025100683015098441c0c0401408030080279228dc19eaca642fd5c813a9b8bc571d0e03411070300c050200c04010056ab358ab556a350a7d3a9b4ca5d228d45a250a83409ecf2772993c9a49239148641198c4562913874321308813fdfcfc7dbe9ecf57a3cde4f16eb6db2d66ab49a2d067b399acc6532590c561af578ba5bad568b258aa952a853a993c9d4da6930974aa51249047a31168843a190a84401f8fa7b3d1e4f0773b1d0e66c359a8d26833998c86331180be5e2e970aa54289409e4c251248c44218fc7c3d1e0e872380f074381b0d06430170b0542813090441c0d0602c140703016b358ab556a350a7d36994aa451e8b439fcfa772893c9a4b2491c8641198c45e2d1387432130481bf9f6f87b3d5e2de6e369b2d86bb59a8d36833598cb653218ac35eae570b75a2c958aa532692c9449a451e8e46a31148943a11007f3f1ecf4793c1dcec74399b0d66a34998c86331180be5e2e970aa5429948a2502793094462290c823f1f0f4783b1d0e0401f0f07434190c05c2c1309044200f0602c14090401c0c05992fd5c3a1689615077c3d9c4c25fad15c94391bcda602f968b056230f0763a1c8c8602b148a04e261288c45325fab8743012d52813d9e4d6650a83c19f0f5711d8ea72379b8da6631184c05f2d15cac4f238f8783b1c8e06430158a4502713094450a83be1ece263afd64ae4a1c8de6d2e168b056218f0763a1c8d45a27130944554a04f6793a9942a0f067c3d5c47c391bcdc6d2f168ae562791c783b1c8e06a2d138984b3c9ac19ecf5612d1647c3a988bc3c1d0e06a30168a295399bcb2190783401fcfb7c3d5c4c762b0d84b65a2cd64ac55a50f87b3c9e0ec753a1ccd06733194c86331184c05f2f174b8532913c9a492411c8c442190882401f0f476391c0dc6c351a0c86230178b85a2c158a850241188679067aad1647c3a988bc3c1d8e0602d144de15067dbd9eae263b0d84b459ac954943e1e8f2773b1d4e86a34998ca6431184c05e2e970a250279308e43210fc7c3c1d0e06a34198c05e2d160ac5429140904622cde6b3197cae4f218fc7637198ac461b0b83c0e02f176badcee56fb75b2d764b1d8ac360afc01faf97bbcde4f177badcee27037dbadb6cb59aad26833d9ccd6632d94c95b2d566b156aad52a853a9948a04ea7132974aa51249047a31168843a190a84401fcfc7d3218cc05f2e970aa5429948a25027134984b241188642200f4783b1d0e46e361a8d06230168b054281208c44211007c3c1d0e06c32180b8582a1409044200f07034160a048200e06c5e2709828541d98cb653258ec24a23d1887420f0763a1c8d4602d140803c180a8441c08036a2f377ba5cee16fb65aed568b3592c560afd7a1907833f9f6f87b3d5b0d76b351a6d065b2992c862b0d84bf5ead166b2572b156aa47235188a44a1d088340a00fe7e3c9d8ea70379b8d46833998c4612f168b2582b94ca4512813c6833190c45e2e160ac54291389848231108432170a8502612080381a0c058281208038180a0301004019ecee6f3598cbe0f0380bf5e2ed75b7dbad96bb4d9ecb64b1d8ac360afc46170a83c0a00f97bbcde4f177b9dc4e06eb6db2d5693419ece66b3196ca64b1d84bf5f2ed6eb65aac560ad55aa550a753249208f45a210e8642a110481401fcfc7d3d9e8f0773a1cce46f369b0d66a349a0ce6431974b85b2c958aa5429948a2501b8d86a2d160a85027128904622108803e1e0e8703612088401e0e0682c14090401c0c04018080384c15f6f377b9dcadf6eb55a2cb64b1d8ac360afc461507803f5f2f771379b8d96c35dacd469b4198cb653258ebf5f2ed72b85bad966ad55a99269147a391a8c452250e8340a00fe7e3e9ecf4783b9c8de6d361acd4693419cc8633017cba5c2d964ac552a14ca451280dc6c351a0c4602d13894482311084401f0f074381b0c8602e160a85024110803c1c0d0200c0401c260afb74b85aad166833e1ecf565b2990c7612fd68b25723d188742204f875379b8c45e2d160ae35180b4502510078341509838180803014060200802faae020073597cae4f2390c7e37198ac461ae772b8dbedd6db65aec561b057ebd1185c2a0f068140600fd7cbcde4f16eb6db2d66ab49a2d067b399acc6532590c7612f976b75b2d566ad5429d4ca4502712a94492411e8c45a210e8642a11007e3e9f0f67a3c1dcea74399b0d66a349a0ce6632990c6613017cba5c2a950a25027934984b2411c8c43210f4783a1c8e03c1d0e06c34190c05c2c150a04c241107034180b0501c0c05cae532590c5e270f86ba5cee570b7dbad96bb258ec561af446170a83401faf97bb79b8da6cb61aed66a34da0cd6632d94c863b097cb95c2d966ad55a992c9449a451e8e46a31148943a11007f3f1f0f67a3c1dcea74399b0d66a34998ca6431984c05f2e970aa5429948a25027938984b239188642200f4783b1d0e0401f0f07434190c05c2c1309044200f0602c14090401c0c05c38680b84c15f57eb4592b8763a180b44b7d5fab87425c5e270f84c1419f0f67ab1d84b4591f0ea622f0ec74391c0d4602d1461f0982833d568b23e1d4c45e1e0ec7438180b73b9bcd6632f93c7e331588c360f017abc5daeb73b95bedd6cb5da6cf65b258ec561b057ea752a853e9b4ca45168943a1506813d9dce26d3599cca6330974ae552491c86411f8e46a33188bc5a2b145a2c962af572b154a95429d4c9e4ea6d34984ba55288c45a210e8642a110481401fcfc7d3017cba5c2d160ac552a14ca4512812892462291086411f8f4783b1d0e46632180bc5c2d158a450261289046221086430170b0542812088401e0e0682c14090401c0c04018080394c963f1789c461f0983c1602fb79bc5deed74b8dc2db6ab459ecd64b1582bf5eaa51e893f9f4f679379acca5d2d964ae4b228f476391b8cc5e2b1489ab1548e46a2d1489442190a8341200fe7e3e988c05f2f174b85a2c15cac552a14ca4512813c92462210c823f1f0f4763a1c8e06632180bc5c2d158a45026128904622108642e150a04c241007034180b050241007030140602008033d9dcde6b3197cae431f8ec6e331588c36170380bf5e2ed75b9dcad96bb4d9ecb64b1d8ac360afd4aa14fa6d329744a0d027b3b9d4d6652e95caa4f269248e43208fc7235198c45e2d158a2d96ab3582b556a95429d4ca45027132954a249208f462190a8441205007f3f1f4c8633017cb6592b154a85329144a04e26930964823108803d1e0ec74391b8d86a34188c0582a1409c4a241188842200f8783a1c0d86430170b054280b05024100703010060200e531f8bc4e230f84c05f6f378bbddae96db55a2cf66b258ac15faf52a8f449fcfa7b3c9d4e66f35994ba5b2c95ca651259147a3b1c8dc66291356aad269248a411c8d432150682401fcfc7d32990c6613017cb6592b154a85329144a04f269208e46211007a3b1d0e470371b0d46831180b0542813894482311084401e0e06c34190b8542813058281208038180a03010040192c4e1f0983c15f6f378bbdd2e370b459ac762b0d82bd4aa04f6793a9ccde652c94ca24b1f8ec7237168a44d5693492451c8d45a29128341200fe7e32990c2602e970b25629944a04f269308e431e0e872381b8d86a34188c05a271289046220f8783a1c0d0602e160a84c24110803c1c0d0601004010062f1387c260afb74b85aad1669ecf27535994a6451c8dad164ae47a310e8440988bc5a2c15c763a1c8e06a30168a04a200f0682a130703010060280c040100653258fc5e230f84c1e0b017dbcddae973b8dc2df6db65aed567b352a8f449fcfa7b3c9d4e66f35994ba5b2c95ca6512792c9245219047a3b1c8dc696cb34a24d208f47231168a44a210e864220d02653218cc2602f974b85b2c958aa54299489e4d2411c8c43211007a3b1c8e06e361a8d06230168b0542813894482310880381b0d0642a1409848200e06830160a048200a0300802faae020072992c662f1386c260afb79bbdcee56fb75b2d76ab4596c963b1586c15fae56eb358ab5569147a2d0e853f9f4ee6f2d9649247219047a3b1a8cc622f168ac518ac35eaf172b85ba6930964a2391a8c452250e8441a05007f3f1f4f0773a1cce270369b0d66a349a0ce4a249188a44219047e3d1e0ec7439198c8602f170b45629140984a241188842190c05c2c150a0482210078381a0b05024100703010060200ea32589c3e0f0580bede6f177b8dc2db68b358ec561b057a95409ecf275399acca59299448a3f1d8e46e2d1489a4d249145a29128642a0d04803f9f8f87a3c1dcea74391bcdc6a349989a4c21908783a1c8e06e361a8b4582a1409c4a24118883e1e0e8703412088401e0e068301609038180a04010040195ca6431789c3612fb79bbdcee56cb5daad165b258ec561b057e95479fcfa733796cb24f269248e43208f47635198c45e2d158a31d84bf5f2ed72b85ba812c9449a451e8e46a31088340a00fe7e3e9ecf474399c8de6d361acd4693419c9c4d2612c9046211007a3c1d8e872371b0d46831180b0542813894482311084401f0f074381b0c8602e160a850160a048200e060200c0401d462f0f84c05f6ef74b6daacd61afd7a813d9e4ea6f35994a651259147e391b89a4d228e46a190a83411fcfc7c3d1d4e873391bcdc6d3311c8c3c1d8e470351a0c4602c150a04e2511888401f0e86c34190c05c2c150a04c14090401c0a04018040189c3e13057dba5c2d1669e4ea6b3294c8a391b63b097e8f4621d08813e1d4de6e1e0e87035180b450250f0683015098441c0c030140802008030f84c15f6e970b34f26b3294c8a391b612fd188742204f875379b8783b1c0c05a281288034180a84c220e060200a040180401a4d1e87419dcde6b3398cbe4f1f8cc56230d73b95c6df6eb6db2d769b3d96c561b057ebd5cad566b156aad52a752a8d429f4ea6d329146a2d128541a04f6793b9248e45219047e391b8d46631158a44d8ac35eaf174b75a2c962af572a952a853a993c9d4da6930974aa51188b4421d0c854220902803f1f4f2783b9d8e873389c0da6c359a8d26833998c4602f978ba5c2c15cac552a144a04f251248c44218fc7c3d1e0e872380c8602e160a8502612088381a0c058280e0602810040100653258bc4e1f0d74b9dcae16fb75b2d76ab459acb64b1d8ac35eae566b156aad4ea350a7d369948a3d16873f9f4ee4b2491c86411e8ec6a33188bc5a26c561af572b85bad164ae562a94c9a4b2511c8d4622912874220d02803f9f8f2783b9d8e873389b4d86b351a4cc623017cbc5d2e168b0572b154a85329144a04f251188a43208fc7c3d1e0ec74380c8602e1609848221007830160a048200e060281006020068f419dcde6b3398cbe4f1f8cc56230d71b7dbadb6cb5da6cf65b258ec561b057ebd5cad566b156aad52a752a8d429f4ea6d329746a2d128742a0cf6793b94c9e4d2290c82391b8d45e2d158a44d8ac35eaf174b75aac962af572b154a953a993c9d4da6930974aa51249047a210e8542209027f3f1f4f67a3c9e0ee763a1cce270369a8d26833998c8632f174b85a2c15cac5329144a04f261148843208fc7c3d1d8e872381007c3c1d0e06c3410078381a0c048200e060280c040100677379acc65f2791c863f1d8dc66230d71b7dbadb6cb5d9ecb64b1d82bf5eacd62ad55a95429f4ea6d329744a0d027b3c9dca64f2691486411f8e46e35198c45e2d158a44d8ec25faf976b75b2d562b056aad50a65227132944823d168843a190881401fcfa7c3d9e8f0773a9d0e672379b8da6c359a0ce6632990c65d2e16cb2562a950a652279389a4c21908803d1e0ec72381007c381b0d0482210078381a0c0582812080281006010066b2f95c8e431f8dc662b1186b9dcadb6cb5da6cf65b1586c15faf566b156aad4aa14fa7536994ba2506813d9e4ee532793492472290c823f1c8dc6a33188ac5226c7612fd7cbb5bad96ab3582b550a753291409c4aa51249047a310c854220902803f1f4f87b3d1d4e873391bcdc6d361acd4693419ccc653218cc2602f96cac552a144a04f26930964823918843d1e0e872380f074381b0d06430170b0542813058280e06028100401006a32b94c862f1387ba5cee56cb5daad166b2d92c762b0d7aa14fa6d3295479fcfa512793496492390c823d1d8d46631178b44d8ec25faf972b85b2cd5aab53251269147a391a8c4220d02803f9f8f87b3d1d4e873391b8da6c359a8d26632990c6613017cb6592b154a85329144a04f27130964723108803d1e0ec74381007c3c1d0d06430170b04c160a048200e0602810060200653258bc4e1f0d74b9dcae16fb75aad166b2d92c762b0d82bf5eac556a751a853e9b4ca55228f429f4ee51279349649238ec6a2f168ac5226c55eaf170b75a2c95cac55299289348a3d1a8c44a1d027f3f1f4f67a3c9e0ee71381b4d4693419ccc6431988c05f2f174b85a2c15cac5329144a04f26128924622910863b1d0e470200f8783a1c0d8682e160a8502610078381a0c018080200d4653258bc3dd2e772b85bedd6ab3596c963b057ebd4fa652a8f3f9f4a24f2692c92471e8ec6a33188bc5a2b1489b1d7ebe5dad966ad55a51268f47231148943a0d02803f9f4f87b3d1e0ee72379b8da6c359a0ce6632990c6613017cba5c2d964ac552a14ca44f27134984b2411c8c431e0ec72381007c381b0d06430150a04c24110803c1c0d06010060100602f154a04f679359930d84bf5a2cd64ae55250f2783b9d8ea74391bcdc6a34998c46130178ba5c2c15cac512813c8e44219087e3e1e0e872381a0cc6431180b85a2c148a04c251208b5194c962f0f84c15f6f3379631586c25fad166b2572b156943c9e0ec753a1cce06f371b4d06733188c2602f978ba5c2d164ae56299489e492411c8c442190882401f0ec72381a0c86230178b85a2c158a85027130944823aa5027b3c9acc984bf5a2c95c943c9dcec753a1cce46f371b4cc6230980be5e2e968ae562791c8c3e1e0ec72381a0c86230178b85a2c158a85027130944780bc5527b3c9d4d664c761b097eb2572a9287c3d1e4f0773b1d4e86f371a8d26632990bc5d2e160ae56289409e4d26110863f1f0e872381b0d45e2e168ac54291409c4c251188aa9409e4ea6b3263b097eb257250f87a3c9dcec75391b8da6632990c65e2e168ae4f218f8783b1c0d45e2e168b05628138984a23d46531789c3e12fb79bbd2a73379631d86c25faf56cb459ab958ab55250f87b3b1d4e873381bcdc6d351a0cc653218cc4613017cb4592c15cac5329144a04f269249047231047e3e1d8e872381b8d86a33190c4602b150a45027130944622aa4f6793a9acc98ec25fad15c943e1e8ec753a1bcdc6d33194c66230980be5a2b9589e47230f876391c0d46632188c056291409c4c251188aa9409e4ea6b3263b097eb457250f87a3b1d4e46e36998ca6431988c25f2c15c9e47230f8783a1c0d46833190c052281309445a8c96270f84c15f6ef3763afd68b3592b954943e1e8f277379b8d46933194c86230980bc5d2e160ae56289409e4d23910863a1c8e06a33190c4602f170b44e261288c459bcd6673197c9e3f198ac461b0780bc5daeb73b95c6df6eb6db2d764b1d8ac360afd7aa350a7d3a9b4ca5d228d45a250e85419ecf2773a9c4da6b3095caa532793492472290c822f168ac5226fe7e3edf4f87b3d5e8f278ba5cce571b89c0df6eb6db2d669345a0ce66b2d94c964190c6623017cbc5d2e14ca4512813c984a249188a44219047e3e1e8ec74391c0d46632180bc5c2d158a4502311084401f0f074381b0d05c2c150a04c200f0703418090401c0c05cde6b3197cae4f2390c7e3b1b8cc461b0b83c0e02ed75b9dcae36fb75b6d96bb258ec15faf5429f4ea6d329744a0d027b3c9dcea6b2e95ca64f269248e45219046631178b456291380c01faf97bbcde2ef73b89b6d96b355a4d16833d9acc65b2590653218cc2602f974b8552a14ca44f27134984b2411c8c43211007a3c1d8e470371b0d46831180b4582a1409046211007c381b0d06430150a04c24110803c1c0d0602c1409040170ef50d0170f82bedc2cd3c9948a370665320ea6e1d0e05a250d0441c0c030140803010040194c962f1387c36130579bbdd2e772b85bedd6cb5d92c762b0d82bf5eac5569548a3d16853e9dce66f2c9449e4d259248e43208bc5a2b1489c3a19098440dc4de6e369b2d76b34da0cd65b2992c83d9e8f2783b9d8e873351a4d067331309449231148843208fc7c3d1d8e872381a8cc6430178b85a2b148a04622108803e1e0e870361a0b8582a14098401e0e068301208038180b94c96431787c260af374b9dcae16fb75b2d764b1d82bf5ea551e7f3e9ccde5b2c9449e4d259248e43208cc622f168ac52271185c2a0f0671379b4d96c359a8d36833598cb64b20f87b3d1e0ee753a1ccd86b3419ccc4e269309648239188642200f4783b1c8e06e361a8d06230168b054281208c42200f870361a0c8602a14098482210078381a0c05828120802e8f43a0cee6f3599cc65f0780bc5daeb73b95c6df6eb6db2d769b3d96c561b057ebd5cad566b156aad52a752a8d429f4ea6d3271369acce6530974ae552491c8a43208fc72371a8cc622b1489c3a190984409fcfc7dbe9ecf57a3cde4f174b99cae371381bed66ab49a2d067b399acc6532590793c1dcec74399c4e06d361acd4693419ccc623017cbc5d2e160ae562a950a250278cc6430170b452281309448221086430170b0542813090441c0d0602c1407030140802008030982bede6ef74b9dcae16fb75b2d76ab459acb64b1d8ac35eae562ad55a9d46a14fa6d326f2d96496492390c823d1d8d46631178b44e1d0c84c0dfcfb7c3d9eaf171361aed66a34da0cd6632d94c83c9e0ee763a1cce26d361acd46933188c05f2f174b85a2c15cac552a14ca4512813c6630178b456291409448231106430170b04c24110803c180b05024100703014080301003419dcde6b3398cbe0f0178bb5d6e36fb75b6d96bb4d9ecb64b1d8ac360afd7ab95aacd62ad55aa54ea551a853e9d4da64ea6d3599cca612b954a64f2691486411c8dc6a2f168ac52270e8642611027e3edf4f87b3d5e4f174b99cae27037dbadb6cb49a2d06733596ca64b20f67a3c9e0ee763a1cce270369a8d26833998c8632f174b85a2c15cac5329144a04f1a8bc5c2d158a450261288c44211007c3c1d0e06c3410078381a0c048200e060280c0401006773598cbe0f017ebb5d6e36fb75b6d96bb3d96c963b057ebd59ac55aab52a853e9d4da64ea6b32974ae53279348a43208fc72371a8cc622f168ac52271185c2a0f068140600f97bbcde2ef73b89b6d96ab49a2d067b3598cb64b20f87b3d1e0ee753a1cce46f371b4d86b3419ccc653218cba5c2d964ac552a14ca44f1b8d86a2d160a850271289046211007c381b0d0482210078381a0c0582812080281006010065f017ebc5dae772b6db2d769b3d96c561b057ebd59ac55aab52a853e9d4da64ea6b32974ae532793492472290c823f1c8dc6a33188ac52271185c2a0f068140600fd7cbcde4f177b9dc4e06eb6db2d667b399acc65325907c3d9e8ea74399c8de6e369b0d66a349a0ce6632990c6613017cb6562a950a250278d86a34188c058281289044210f074381b0d06430170b0542813058280e06028100401006a3097dbcddee973b95b2d76ab459acb64b1d8ac35ea7d3699399bcb6592893c9a4b2491c86411e8ec6a33188bc5a271185c2a0d007ebe5eee26f371b4d96c35daccd6632d94c83e1ecf4753a1cce46e369b0d66a34998ca6431984c05f2d964ac552a14ca4512813c6e351a0c0582a1409c4a2411888401f0f07434190c05c2c13058281208038180a04018080184c15f6f377ba5cee570b7dbad568b3596c963b1586c15faf556a751a853e9b4c9ccde592893c9a4b2491c7635178b45629138742610fe7dbe1ecf571379b8da6cb5dacd36832d94c9641ecf4793c1dce270369a8d26833998c86331180be5e2e970b4582b958a652289409e35198c8602f170b44c251188842200f8783a1c0d8682e160a8502610078381a0c018080200d4613057dbcdd2e772b85bedd6ab3596c963b057ebd4c9ccde5b2c9449e4d259248e3d1d8d46631178b456291388c2a0f06803f5f2f771379b4d96c359a8d36833196c9641f0f67a3c1dce46f371b4d86b3419ccc653218cc2602f974b85b2c958aa54299489e371b0d46831180b44e251208c42200f870361a0c8602a14098482210078381a0c0200c0200aa4f6793a9acca0f067c3d9eae23e1d4de6e36978ba5c2d160ae562790c7c3b1d0e47035170b45228138984a22c5e1f09828541df0f53e1d4c45e278f878391a8a30982becc996ca5a2c95c8c43a071789c25f6e56cb5daad165a04f66b328fc7234e26b33196ca64a51269147235188441a09027f3f62f1382bedbad568b2d027b3a9947e391a7134198cb65325288f46a290e8341204fd7d993295c81c5e270f84c15d2e13d9e4ea6b29913e1ecf565b2992c85a2c91e8c43a132992c7e2f1187c260f0580bcddae973b8dc2df6db65aec960afd7a9547a24fe7d3d9e4ea73379acba5b2c95ca6512792c92452190466291380389bcda6c359a8d368b419ecd65b2590b659aad28934823d1c8c45a29128843a1908803f9f72589c3e130782c05e6f177ba5cae370b7dbadb6cb1d8ac35ea5502793a9ccde6b2c94ca24f2692c8e45208b44dc4dc6d365aed469b45a0ce6632990b34a24d249147a391a8c45a2912874321508803f9fb0f84c15d2e13c94c89eacc65b2990b4592310f82becc994bf43a06fb32652fd1881c4e1f0982ba5c2793a9aca645066632990c247a310e84c3e130574b84f26b299141998cb642310e84c260f0580bede2ef76ba5cee370b7db6d96bb459ecd62b057ebd549bcd6652e96cae4b2491486411e8e46e35198ac52270c7f3edecf571361aed66a349a2d067b399aca64b218ac35eaf168b2572a91c8d4622d148843a190a8441a0902803f1f70782c05f6f378bbddae370b7db6d96bb55a2cf66b258ac15faf55275399acca592b94ca24f2290c823b1c8dc6a2b1489c31f6f87b3d5c4de6e369a6d268b419ccd65b2992c862b0d7abc592b958aa49a49229047a25108742a1104813f9f8fba8c1e0b017dbcddae370b7db6d96bb559ecd64b057ebd3a9ccd6652e96cb257299449e45219047a3b1c8dc6a331489c1e0d0071379b4d469b45a0cf65b2590c7612fd6cab49a411e8b452251087432110681401ff5183c1602fb79bc5dee370b7dbadb6cb459acb63b1586bd3a9ccd6652c94ca24f26914823f1d8dc6a2d1385419c4dc6d351a6d16833998ca6431d84bf49a49228f45a29128743215088341204fe7ec15f6d568b2cea6b1f8e3e1eccc64ac95c8f4220f5184c05f6f177bb5d2e76db65aed167b358ac15faf4ea73379acca5d2d95ca6512792c9245208f472371a8cc52270783401c4dc6d361aed667b3994c96431d84bf5b2cd24914823d1c8d462190a8441a0902803f6a30980beddee973b95b6d76ab3596c35e9d4de6b3294ca24b239147e371385419c4da6bb5998cb6431d84bf49a451e8e46a310c854220d04813f9fb0982beddee973b95c6e16eb559acb61afd7aa93a9bcca532892c8e391b89be1eae26d35dacd368b2d92c85a2c95caa49a451e8d462250e82409fcfda8c260f057dbc5dee972b8dc2df6eb459acb62b0d82bd3a9ccde65299449e4b238fc72371a8a44e150783389b8da6bb51a2d06632992c863afd669248a3d1c8d462290e8341204fda8c260afb74b9dcae370b75aacd65afd7a7537994a651258fc7237138541e0ce26d359a6d16632d92c863afd268f47231148943a0d027fd462f0f70b75b6d96bb559acb409ecf251228fc72371a89c2a0f066d345a0cc65b2590c25fa51268a44a1d088340ea31789c3dc2dd6ab459acb5ea04f253228fc6e351385419b4d16632d94c863b097e9447a290e8441a0903a8c4e1ee972b6db2d166b2d027b3c94496451f8e46e35138541e0cda6632992c8612fd289147235188441a09027ec4e1ee970af5027b29913d9eada6632568b247a131789ba5c2813c94c8a150665b298ec24621f0f84c15f67932833d57eb4592bb0f84c15f67932833d57eb4592bb5189c3e0afb549ecf26b3283c19ecf5713097eb2572530f7d9e4ca0cf55fabb518bc3e0afb54a04f26b3285419f0f5713097eb2572530f7d9e4ca0cf55fabafaaed462f0f84bed527b3c9acca0f067c3d5c4c25fad15c94d462f0f82bed527b3c9d4ca0f067c3d5c4c75fac95c94c3df67932833d57eae

def readFirst (i : Nat) : Nat := Far.read firstData 9 i
def offset (i : Nat) : Nat := Far.read offsetData 14 i
def rowSize (i : Nat) : Nat := offset (i+1) - offset i
def readLikeAt (i j : Nat) : Nat := Far.read likeData 9 (offset i + j)
def readLike (i j : Nat) : Nat :=
  if j < rowSize i then readLikeAt i j else 0

def firstList : List Nat := (List.range 131).map readFirst
def likeList (i : Nat) : List Nat := (List.range (rowSize i)).map (readLikeAt i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private theorem certifyFirst : firstList = Far.firsts := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
private theorem certifyLikes00 : ∀ j : Fin 12,
    likeList (0+j.val) = Far.likes (readFirst (0+j.val)) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
private theorem certifyLikes01 : ∀ j : Fin 12,
    likeList (12+j.val) = Far.likes (readFirst (12+j.val)) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
private theorem certifyLikes02 : ∀ j : Fin 12,
    likeList (24+j.val) = Far.likes (readFirst (24+j.val)) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
private theorem certifyLikes03 : ∀ j : Fin 12,
    likeList (36+j.val) = Far.likes (readFirst (36+j.val)) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
private theorem certifyLikes04 : ∀ j : Fin 12,
    likeList (48+j.val) = Far.likes (readFirst (48+j.val)) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
private theorem certifyLikes05 : ∀ j : Fin 12,
    likeList (60+j.val) = Far.likes (readFirst (60+j.val)) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
private theorem certifyLikes06 : ∀ j : Fin 12,
    likeList (72+j.val) = Far.likes (readFirst (72+j.val)) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
private theorem certifyLikes07 : ∀ j : Fin 12,
    likeList (84+j.val) = Far.likes (readFirst (84+j.val)) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
private theorem certifyLikes08 : ∀ j : Fin 12,
    likeList (96+j.val) = Far.likes (readFirst (96+j.val)) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
private theorem certifyLikes09 : ∀ j : Fin 12,
    likeList (108+j.val) = Far.likes (readFirst (108+j.val)) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
private theorem certifyLikes10 : ∀ j : Fin 11,
    likeList (120+j.val) = Far.likes (readFirst (120+j.val)) := by decide +kernel

private theorem certifyLikes (i : Nat) (hi : i < 131) :
    likeList i = Far.likes (readFirst i) := by
  rcases Nat.lt_or_ge i 12 with h00 | h00
  · simpa only [Nat.zero_add] using certifyLikes00 ⟨i, h00⟩
  rcases Nat.lt_or_ge i 24 with h01 | h01
  · have hj : i - 12 < 12 := by omega
    have he : 12 + (i - 12) = i := by omega
    simpa only [he] using certifyLikes01 ⟨i - 12, hj⟩
  rcases Nat.lt_or_ge i 36 with h02 | h02
  · have hj : i - 24 < 12 := by omega
    have he : 24 + (i - 24) = i := by omega
    simpa only [he] using certifyLikes02 ⟨i - 24, hj⟩
  rcases Nat.lt_or_ge i 48 with h03 | h03
  · have hj : i - 36 < 12 := by omega
    have he : 36 + (i - 36) = i := by omega
    simpa only [he] using certifyLikes03 ⟨i - 36, hj⟩
  rcases Nat.lt_or_ge i 60 with h04 | h04
  · have hj : i - 48 < 12 := by omega
    have he : 48 + (i - 48) = i := by omega
    simpa only [he] using certifyLikes04 ⟨i - 48, hj⟩
  rcases Nat.lt_or_ge i 72 with h05 | h05
  · have hj : i - 60 < 12 := by omega
    have he : 60 + (i - 60) = i := by omega
    simpa only [he] using certifyLikes05 ⟨i - 60, hj⟩
  rcases Nat.lt_or_ge i 84 with h06 | h06
  · have hj : i - 72 < 12 := by omega
    have he : 72 + (i - 72) = i := by omega
    simpa only [he] using certifyLikes06 ⟨i - 72, hj⟩
  rcases Nat.lt_or_ge i 96 with h07 | h07
  · have hj : i - 84 < 12 := by omega
    have he : 84 + (i - 84) = i := by omega
    simpa only [he] using certifyLikes07 ⟨i - 84, hj⟩
  rcases Nat.lt_or_ge i 108 with h08 | h08
  · have hj : i - 96 < 12 := by omega
    have he : 96 + (i - 96) = i := by omega
    simpa only [he] using certifyLikes08 ⟨i - 96, hj⟩
  rcases Nat.lt_or_ge i 120 with h09 | h09
  · have hj : i - 108 < 12 := by omega
    have he : 108 + (i - 108) = i := by omega
    simpa only [he] using certifyLikes09 ⟨i - 108, hj⟩
  have hj : i - 120 < 11 := by omega
  have he : 120 + (i - 120) = i := by omega
  simpa only [he] using certifyLikes10 ⟨i - 120, hj⟩

private theorem first_eq (i : Nat) (hi : i < 131) : readFirst i = Far.primary i := by
  have h := congrArg (fun l : List Nat => l[i]?) certifyFirst
  change ((List.range 131).map readFirst)[i]? = Far.firsts[i]? at h
  rw [List.getElem?_map, List.getElem?_range hi] at h
  exact congrArg (fun v : Option Nat => v.getD 0) h

private theorem like_eq (i j : Nat) : readLike i j = ((likeList i)[j]?).getD 0 := by
  unfold readLike likeList
  rw [List.getElem?_map]
  by_cases hj : j < rowSize i
  · rw [ite_eq_left hj, List.getElem?_range hj]; rfl
  · have h : (List.range (rowSize i))[j]? = none :=
      List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hj)
    rw [ite_eq_right hj, h]; rfl

def cachedBatchIds (i j : Nat) : List Packed :=
  if i < 131 then
    let a := readFirst i
    let b := readLike i j
    ((likeList i).filter fun c => Nat.ble b c &&
      Nat.beq (Nat.land (Far.edgeKey b) (Far.edgeKey c)) 0).map fun c => (a,b,c)
  else farBatchIds i j

theorem cachedBatch_eq (i j : Nat) : cachedBatchIds i j = farBatchIds i j := by
  unfold cachedBatchIds
  by_cases hi : i < 131
  · rw [ite_eq_left hi]
    simp only [like_eq i j, certifyLikes i hi, first_eq i hi, farBatchIds, Far.triples]
  · rw [ite_eq_right hi]

theorem fallback (i j : Nat) (hi : 131 ≤ i) : cachedBatchIds i j = farBatchIds i j := by
  simp only [cachedBatchIds, ite_eq_right (Nat.not_lt.mpr hi)]

end KTen.Batch.IndexCache

namespace KTen.Batch
open Front

def forceN {α : Type} (x : Nat) (f : Nat → α) : α :=
  Nat.casesOn (motive := fun _ => α) x (f 0) (fun k => f (Nat.succ k))

theorem forceN_eq {α : Type} (x : Nat) (f : Nat → α) : forceN x f = f x := by
  cases x <;> rfl

def rawPair (i j t trans : Nat) :=
  let g := iso i j
  Carrier.poolF (farAxis i) (farAxis j) t trans g.1 g.2.1 g.2.2

def simple (i j k x y z : Nat) : Bool :=
  let xs := rawPair j k x 0
  let ys := rawPair k i y 0
  let zs := rawPair i j z 1
  Fast.staged (xs.map Prod.snd) (ys.map Prod.snd) (zs.map Prod.snd)
    (inspectAt (farAxis i,farAxis j,farAxis k) (x,y,z) (iso j k) (iso k i) (iso i j) xs ys zs)

end KTen.Batch

namespace KTen.Dense
open Front Front.Carrier Gate Fast

def tableCore (x y trans k r s a b c d : Nat) : Nat × Nat :=
  let w := carrier k
  let a₀ := w.getD a 0
  let a₁ := w.getD b 0
  let a₂ := w.getD c 0
  let a₃ := w.getD d 0
  let code := mega x y r s (pads trans) a₀ a₁ a₂ a₃
  let compatible := decidePairs a₀ a₁ a₂ b c d
  let alive := Nat.shiftRight (swar (rep 36 896) code) 35
  (code, Nat.land alive compatible)

def stored (x y t trans k r s : Nat) : Nat × Nat :=
  strict (canonical r s (slot t 0)) fun a =>
  strict (canonical r s (slot t 1)) fun b =>
  strict (canonical r s (slot t 2)) fun c =>
  strict (canonical r s (slot t 3)) fun d =>
  tableCore x y trans k r s a b c d

def view (p : Nat × Nat) := gatherM p.1 224 p.2

-- Move only selected whole lanes.  Moved entries do not collide with stationary entries.
def advance (n mask shift : Nat) :=
  let u := Nat.land n mask
  Nat.lor (Nat.xor n u) (Nat.shiftLeft u shift)

def cycle (s : Nat) (p : Nat × Nat) :=
  let d := Nat.shiftLeft 144 s
  let m := Nat.mul (Nat.land (Nat.shiftRight p.2 s) (rep 144 224)) (2^144-1)
  (advance p.1 m d, advance p.2 m d)

-- With base 2^144, dividing the missing markers by base minus one counts
-- the empty lanes strictly to the right of each occupied lane.
def beginAt (code z : Nat) :=
  let m := Nat.mul z (2^144-1)
  let q := Nat.div (Nat.xor (rep 144 224) z) (2^144-1)
  (Nat.land code m, Nat.land q m)

def route (u : Nat × Nat) :=
  cycle 7 (cycle 6 (cycle 5 (cycle 4 (cycle 3 (cycle 2 (cycle 1 (cycle 0 u)))))))

-- The lane base is one modulo 257.  There are at most 224 lanes, so
-- this remainder is the exact count, not only a congruence.
def compress (p : Nat × Nat) :=
  let n := Nat.mod p.2 257
  let t := route (beginAt p.1 p.2)
  (n, Nat.shiftRight t.1 (Nat.mul 144 (Nat.sub 224 n)))

-- Repeat a short block with spacing one lane less than the destination
-- stride.  The diagonal entries then have exactly the requested spacing.
def stretch (stride size w : Nat) :=
  let r := Nat.mul (rep (Nat.mul 144 stride) size) (2^144-1)
  let v := rep (Nat.mul 144 (Nat.sub stride 1)) size
  Nat.land (Nat.mul w v) r

def spread (nx : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | t+1, ny, w =>
    let m := Nat.sub nx 1
    bif Nat.ble ny m then stretch nx ny w else
      let v := Nat.mul 144 m
      let q := Nat.land w (Nat.sub (Nat.shiftLeft 1 v) 1)
      let r := spread nx t (Nat.sub ny m) (Nat.shiftRight w v)
      Nat.lor (stretch nx m q) (Nat.shiftLeft r (Nat.mul v nx))

def tall (nx ny w : Nat) :=
  bif Nat.ble nx 1 then w else spread nx ny ny w

def packedVia (g : F) (nx n xy w low hi mask : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | m+1, z, k =>
    let v := Nat.land z (2^144-1)
    let bits := sw2 low hi mask (Nat.land xy (Nat.mul v w))
    let rest := packedVia g nx n xy w low hi mask m (Nat.shiftRight z 144) (Nat.add k 1)
    bif Nat.beq bits 0 then rest else
      (pick n n 0 bits).all (fun t => g (Nat.mod t nx, t / nx, k)) && rest

def prepareDense (nx ny x y : Nat) :=
  times nx ny (Nat.mul x (rep (144*nx) ny)) (Nat.mul y (rep 144 nx))

def dense (a b c : Nat × Nat) (g : F) : Bool :=
  let p := compress a
  let q := compress b
  let r := compress c
  let nx := p.1
  let ny := q.1
  let n := Nat.mul nx ny
  let xy := prepareDense nx ny p.2 (tall nx ny q.2)
  let w := rep 144 n
  let low := rep 36 (4*n)
  packedVia g nx n xy w low (Nat.shiftLeft low 35) (Nat.shiftLeft w 35) r.1 r.2 0

def bound (i j t trans : Nat) :=
  let g := iso i j
  stored (farAxis i) (farAxis j) t trans g.1 g.2.1 g.2.2

def joined (i j k x y z : Nat) : Bool :=
  let a := bound j k x 0
  let b := bound k i y 0
  let c := bound i j z 1
  dense a b c (inspectAt (farAxis i,farAxis j,farAxis k) (x,y,z) (iso j k) (iso k i) (iso i j)
    (view a) (view b) (view c))

end KTen.Dense

namespace KTen.Dense
open Gate Front

def marks (ws : List Nat) : Nat := (ws.map (fun i => 2^(144*i))).sum

def Valid (ws : List Nat) : Prop :=
  ws.Pairwise (· < ·) ∧ ∀ i ∈ ws, i < 224

private theorem marks_cons (a : Nat) (ws : List Nat) :
    marks (a :: ws) = 2^(144*a) + marks ws := rfl

private theorem valid_nodup {ws : List Nat} (hs : Valid ws) : ws.Nodup :=
  hs.1.imp Nat.ne_of_lt

private theorem valid_len {ws : List Nat} (hs : Valid ws) : ws.length ≤ 224 := by
  have hsub : ws ⊆ List.range 224 := by
    intro j hj
    exact List.mem_range.mpr (hs.2 j hj)
  simpa using (valid_nodup hs).length_le_of_subset hsub

private theorem pow_slot_mod (i : Nat) : 2^(144*i) % 257 = 1 := by
  rw [Nat.pow_mul, Nat.pow_mod, show (2^144 : Nat) % 257 = 1 by decide]
  simp

private theorem count_mod (ws : List Nat) : marks ws % 257 = ws.length % 257 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    rw [marks_cons, List.length_cons]
    calc
      (2^(144*a) + marks ws) % 257 =
          ((2^(144*a) % 257) + (marks ws % 257)) % 257 := Nat.add_mod _ _ _
      _ = (1 + ws.length % 257) % 257 := by rw [pow_slot_mod, ih]
      _ = (ws.length + 1) % 257 := by rw [Nat.add_mod_mod, Nat.add_comm 1]

theorem count_marks (ws : List Nat) (hs : Valid ws) :
    Nat.mod (marks ws) 257 = ws.length := by
  change marks ws % 257 = ws.length
  rw [count_mod, Nat.mod_eq_of_lt (lt_of_le_of_lt (valid_len hs) (by decide))]

private theorem marks_dvd (ws : List Nat) (b : Nat)
    (hb : ∀ j ∈ ws, b ≤ 144*j) : 2^b ∣ marks ws := by
  induction ws with
  | nil => simp [marks]
  | cons a ws ih =>
    rw [marks_cons]
    obtain ⟨u,hu⟩ := Nat.pow_dvd_pow 2 (hb a (by simp))
    obtain ⟨v,hv⟩ := ih (fun j hj => hb j (List.mem_cons_of_mem _ hj))
    exact ⟨u+v, by rw [hu,hv,Nat.mul_add]⟩

private theorem marks_allbit (ws : List Nat) (hP : ws.Pairwise (· < ·)) (v : Nat) :
    (marks ws).testBit v = decide (∃ i ∈ ws, 144*i = v) := by
  induction ws with
  | nil => simp [marks]
  | cons a ws ih =>
    obtain ⟨hl, ht⟩ := List.pairwise_cons.mp hP
    have hd : 2^(144*a+1) ∣ marks ws :=
      marks_dvd ws (144*a+1) fun j hj => by have := hl j hj; omega
    have hor : marks (a :: ws) = marks ws ||| 2^(144*a) := by
      obtain ⟨u, hu⟩ := hd
      rw [marks_cons, Nat.add_comm, hu]
      apply Nat.two_pow_add_eq_or_of_lt
      rw [Nat.pow_succ]
      have hp : 0 < (2 : Nat) ^ (144*a) := Nat.two_pow_pos _
      omega
    rw [hor, Nat.testBit_or, ih ht, Nat.testBit_two_pow]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro (⟨j,hj,he⟩ | he)
      · exact ⟨j, Or.inr hj, he⟩
      · exact ⟨a, Or.inl rfl, he⟩
    · rintro ⟨j,hj,he⟩
      rcases hj with rfl | hj
      · exact Or.inr he
      · exact Or.inl ⟨j,hj,he⟩

theorem marks_bit (ws : List Nat) (hs : Valid ws) (i q : Nat) (hq : q < 144) :
    (marks ws).testBit (144*i+q) = decide (q=0 ∧ i ∈ ws) := by
  rw [marks_allbit ws hs.1]
  have e : (∃ j ∈ ws, 144*j = 144*i+q) ↔ q=0 ∧ i∈ws := by
    constructor
    · rintro ⟨j,hj,hv⟩
      have he : j=i := by omega
      exact ⟨by omega, he ▸ hj⟩
    · rintro ⟨rfl,hi⟩
      exact ⟨i,hi,by simp⟩
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using e

private def Dbase : Nat := 2^144

private def ser (n : Nat) : Nat := Gate.rep 144 n

private theorem ser_zero : ser 0 = 0 := Gate.rep_zero _

private theorem ser_succ (n : Nat) : ser (n+1) = Dbase * ser n + 1 :=
  Gate.rep_succ _ _ (by decide)

private theorem ser_add (i j : Nat) :
    ser (i+j) = Dbase^i * ser j + ser i := by
  induction i with
  | zero => simp [ser_zero]
  | succ i ih =>
    rw [show (i+1)+j=(i+j)+1 by omega, ser_succ, ih, ser_succ, Nat.pow_succ]
    ring

private theorem ser_le {i j : Nat} (h : i ≤ j) : ser i ≤ ser j := by
  calc
    ser i ≤ Dbase^i * ser (j-i) + ser i := by omega
    _ = ser (i+(j-i)) := (ser_add i (j-i)).symm
    _ = ser j := by rw [Nat.add_sub_of_le h]

private theorem ser_split (i j : Nat) :
    ser j = Dbase^i * ser (j-i) + ser (min i j) := by
  by_cases h : i ≤ j
  · rw [min_eq_left h, ←ser_add, Nat.add_sub_of_le h]
  · have h' : j ≤ i := by omega
    rw [Nat.sub_eq_zero_of_le h', min_eq_right h', ser_zero, Nat.mul_zero, Nat.zero_add]

private theorem ser_mul (n : Nat) : (Dbase-1)*ser n+1 = Dbase^n := by
  induction n with
  | zero => simp [ser_zero]
  | succ n ih =>
    have hb : Dbase-1+1=Dbase := by decide
    calc
      (Dbase-1)*ser (n+1)+1 = Dbase*((Dbase-1)*ser n)+(Dbase-1+1) := by
        rw [ser_succ]
        ring
      _ = ((Dbase-1)*ser n+1)*Dbase := by rw [hb]; ring
      _ = Dbase^(n+1) := by rw [ih, Nat.pow_succ]

private theorem ser_mod (n : Nat) : ser n % Dbase = if n = 0 then 0 else 1 := by
  cases n with
  | zero => simp [ser_zero]
  | succ n =>
    rw [ser_succ, Nat.mul_add_mod]
    simp [Nat.mod_eq_of_lt (by decide : 1 < Dbase)]

private def ssum (ws : List Nat) : Nat := (ws.map ser).sum

private def upperSum (ws : List Nat) (i : Nat) : Nat :=
  (ws.map fun j => ser (j-i)).sum

private def lowerSum (ws : List Nat) (i : Nat) : Nat :=
  (ws.map fun j => ser (min i j)).sum

private theorem marks_split (ws : List Nat) :
    marks ws = (Dbase-1)*ssum ws+ws.length := by
  induction ws with
  | nil => rfl
  | cons j ws ih =>
    change 2^(144*j) + marks ws = (Dbase-1)*(ser j+ssum ws)+(ws.length+1)
    rw [Nat.pow_mul, show (2^144 : Nat)=Dbase by rfl, ←ser_mul j, ih]
    ring

private theorem marks_div (ws : List Nat) (h : ws.length ≤ 224) :
    marks ws / (Dbase-1) = ssum ws := by
  have hp : 0 < Dbase-1 := by decide
  have hw : ws.length < Dbase-1 := lt_of_le_of_lt h (by decide)
  rw [marks_split, Nat.mul_add_div hp, Nat.div_eq_of_lt hw, Nat.add_zero]

private theorem ssum_split (ws : List Nat) (i : Nat) :
    ssum ws = Dbase^i*upperSum ws i+lowerSum ws i := by
  induction ws with
  | nil => simp [ssum, upperSum, lowerSum]
  | cons j ws ih =>
    change ser j + ssum ws =
      Dbase^i*(ser (j-i)+upperSum ws i)+(ser (min i j)+lowerSum ws i)
    rw [ser_split i j, ih]
    ring

private theorem lower_le (ws : List Nat) (i : Nat) :
    lowerSum ws i ≤ ws.length * ser i := by
  induction ws with
  | nil => simp [lowerSum]
  | cons j ws ih =>
    change ser (min i j) + lowerSum ws i ≤ (ws.length+1) * ser i
    have h := Nat.add_le_add (ser_le (Nat.min_le_left i j)) ih
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem lower_lt (ws : List Nat) (i : Nat) (hw : ws.length ≤ 224) :
    lowerSum ws i < Dbase^i := by
  have hb : ws.length ≤ Dbase-1 := le_trans hw (by decide)
  calc
    lowerSum ws i ≤ ws.length*ser i := lower_le ws i
    _ ≤ (Dbase-1)*ser i := Nat.mul_le_mul_right _ hb
    _ < Dbase^i := by rw [← ser_mul i]; omega

private def above (ws : List Nat) (i : Nat) : List Nat :=
  ws.filter (fun j => decide (i<j))

private theorem upper_mod (ws : List Nat) (i : Nat) :
    upperSum ws i % Dbase = (above ws i).length % Dbase := by
  induction ws with
  | nil => rfl
  | cons j ws ih =>
    have hp : ser (j-i) % Dbase = if i<j then 1 else 0 := by
      rw [ser_mod]
      by_cases hj : i<j
      · have hj0 : j-i ≠ 0 := by omega
        simp [hj,hj0]
      · have hj0 : j-i=0 := by omega
        simp [hj,hj0]
    have ha : (above (j :: ws) i).length =
        (if i<j then 1 else 0)+(above ws i).length := by
      by_cases hj : i<j <;> simp [above,hj,Nat.add_comm]
    change (ser (j-i)+upperSum ws i) % Dbase = (above (j :: ws) i).length % Dbase
    calc
      (ser (j-i)+upperSum ws i) % Dbase =
          (ser (j-i) % Dbase+upperSum ws i % Dbase) % Dbase := Nat.add_mod _ _ _
      _ = ((if i<j then 1 else 0)+(above ws i).length % Dbase) % Dbase := by rw [hp,ih]
      _ = (above (j :: ws) i).length % Dbase := by rw [Nat.add_mod_mod,ha]

private def holes (ws : List Nat) := (List.range 224).filter (fun j => decide (j ∉ ws))

private theorem holes_mem {ws : List Nat} {i : Nat} :
    i ∈ holes ws ↔ i < 224 ∧ i ∉ ws := by simp [holes]

private theorem valid_holes (ws : List Nat) : Valid (holes ws) := by
  refine ⟨List.pairwise_lt_range.filter _, fun j hj => (holes_mem.mp hj).1⟩

private theorem one_bit (q : Nat) : (1:Nat).testBit q = decide (q=0) := by
  simpa only [Nat.pow_zero, eq_comm] using (Nat.testBit_two_pow (n:=0) (m:=q))

private theorem high_off {x n k : Nat} (h : x < 2^n) (hk : n ≤ k) :
    x.testBit k = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h
    (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) hk))

theorem rep_bit (i q : Nat) (hq : q<144) :
    (Gate.rep 144 224).testBit (144*i+q) = decide (i<224 ∧ q=0) := by
  by_cases hi : i<224
  · have h := Gate.bit_mulrep 144 224 1 (by decide) i q hi hq
    rw [Nat.one_mul, Nat.mul_comm i 144] at h
    rw [h, one_bit]
    simp [hi]
  · have he : 224*144 ≤ 144*i+q := by omega
    have h0 : Gate.rep 144 224 < 2^(224*144) := by
      simpa only [Nat.one_mul] using Gate.mulrep_lt 144 224 1
        (by decide : 0<144) (by decide : 1<2^144)
    rw [high_off h0 he]
    simp [hi]

private theorem xor_holes (ws : List Nat) (hs : Valid ws) :
    Nat.xor (Gate.rep 144 224) (marks ws) = marks (holes ws) := by
  apply Nat.eq_of_testBit_eq
  intro n
  let i := n/144
  let q := n % 144
  have hq : q<144 := Nat.mod_lt _ (by decide)
  have e : n=144*i+q := (Nat.div_add_mod n 144).symm
  change ((Gate.rep 144 224) ^^^ marks ws).testBit n = (marks (holes ws)).testBit n
  rw [e,Nat.testBit_xor,rep_bit i q hq,marks_bit ws hs i q hq,
    marks_bit (holes ws) (valid_holes ws) i q hq]
  by_cases hi : i<224
  · by_cases h0 : q=0 <;> by_cases hw : i∈ws <;> simp [hi,h0,hw,holes_mem]
  · have hw : i ∉ ws := fun h => hi (hs.2 _ h)
    simp [hi,hw,holes_mem]

private theorem tail_agree (ls rs : List Nat) (i j : Nat)
    (hP : (ls ++ i :: rs).Pairwise (· < ·)) (hij : i<j) :
    j ∈ ls ++ i :: rs ↔ j ∈ rs := by
  have hP' := List.pairwise_append.mp hP
  constructor
  · intro h
    rcases List.mem_append.mp h with hl | hr
    · have ht : j<i := hP'.2.2 j hl i (by simp)
      omega
    · rcases List.mem_cons.mp hr with rfl | hz
      · omega
      · exact hz
  · intro h
    exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h))

private theorem above_holes_len (ls rs : List Nat) (i : Nat)
    (hs : Valid (ls ++ i :: rs)) :
    (above (holes (ls ++ i :: rs)) i).length = 223-i-rs.length := by
  let ws := ls ++ i :: rs
  have hP := List.pairwise_append.mp hs.1
  obtain ⟨hrsLt, hrsPair⟩ := List.pairwise_cons.mp hP.2.1
  have hrs : rs.toFinset ⊆ Finset.Ioo i 224 := by
    intro j hj
    have hj' : j∈rs := List.mem_toFinset.mp hj
    exact Finset.mem_Ioo.mpr ⟨hrsLt j hj',
      hs.2 j (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hj')))⟩
  have hrsN : rs.Nodup := hrsPair.imp Nat.ne_of_lt
  have hN : (above (holes ws) i).Nodup := by
    exact ((valid_holes ws).1.filter _).imp Nat.ne_of_lt
  have he : (above (holes ws) i).toFinset = (Finset.Ioo i 224) \ rs.toFinset := by
    ext j
    simp only [above,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,holes_mem,
      Finset.mem_sdiff,Finset.mem_Ioo]
    by_cases hij : i<j
    · have h := tail_agree ls rs i j hs.1 hij
      change ((j<224 ∧ j∉ls ++ i :: rs) ∧ i<j) ↔
        ((i<j ∧ j<224) ∧ j∉rs)
      simp [h,hij]
    · simp [hij]
  change (above (holes ws) i).length = _
  calc
    (above (holes ws) i).length = (above (holes ws) i).toFinset.card :=
      (List.toFinset_card_of_nodup hN).symm
    _ = 223-i-rs.length := by
      rw [he, Finset.card_sdiff_of_subset hrs, Nat.card_Ioo, List.toFinset_card_of_nodup hrsN]
      omega

theorem gap_digit (ls rs : List Nat) (i : Nat) (hs : Valid (ls ++ i :: rs)) :
    get (Nat.div (Nat.xor (Gate.rep 144 224) (marks (ls ++ i :: rs))) (2^144-1))
      (144*i) (2^144-1) = 223-i-rs.length := by
  let ws := ls ++ i :: rs
  have hw : (holes ws).length ≤ 224 := valid_len (valid_holes ws)
  have hm : (above (holes ws) i).length < Dbase := by
    have h := List.length_filter_le (fun j : Nat => decide (i<j)) (holes ws)
    exact lt_of_le_of_lt (le_trans h hw) (by decide)
  change get ((Nat.xor (Gate.rep 144 224) (marks ws)) / (Dbase-1))
      (144*i) (2^144-1) = _
  rw [xor_holes ws hs, marks_div (holes ws) hw]
  change ((ssum (holes ws) >>> (144*i)) &&& (2^144-1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  change (ssum (holes ws) / Dbase^i) % Dbase = _
  rw [ssum_split (holes ws) i, Nat.mul_add_div (Nat.pow_pos (by decide : 0<Dbase)),
    Nat.div_eq_of_lt (lower_lt (holes ws) i hw), Nat.add_zero, upper_mod, Nat.mod_eq_of_lt hm]
  exact above_holes_len ls rs i hs

theorem marks_of (z : Nat)
    (hz : ∀ i, z.testBit i = true → (Gate.rep 144 224).testBit i = true) :
    ∃ ws : List Nat, Valid ws ∧ z = marks ws := by
  let ws := (List.range 224).filter (fun i => z.testBit (144*i))
  have hv : Valid ws := by
    refine ⟨List.pairwise_lt_range.filter _, ?_⟩
    intro i hi
    exact List.mem_range.mp (List.mem_filter.mp hi).1
  refine ⟨ws,hv,?_⟩
  apply Nat.eq_of_testBit_eq
  intro j
  let i := j/144
  let q := j % 144
  have hq : q < 144 := Nat.mod_lt _ (by decide)
  have hj : j = 144*i+q := (Nat.div_add_mod j 144).symm
  rw [hj, marks_bit ws hv i q hq]
  by_cases ht : z.testBit (144*i+q) = true
  · have hr := hz _ ht
    rw [rep_bit i q hq] at hr
    obtain ⟨hi,h0⟩ := of_decide_eq_true hr
    have hw : i ∈ ws := List.mem_filter.mpr ⟨List.mem_range.mpr hi, by simpa [h0] using ht⟩
    have hz0 : z.testBit (144*i) = true := by simpa [h0] using ht
    simp [hz0,h0,hw]
  · have hb := Bool.eq_false_iff.mpr ht
    rw [hb]
    symm
    apply Bool.eq_false_iff.mpr
    intro hb'
    obtain ⟨h0,hw⟩ := of_decide_eq_true hb'
    exact ht (by simpa [h0] using (List.mem_filter.mp hw).2)

private theorem marks_peel (a : Nat) (ws : List Nat) (hs : Valid (a :: ws)) :
    (marks (a :: ws) &&& (marks (a :: ws)-1)) = marks ws ∧
      (marks (a :: ws) ^^^ marks ws) = 2^(144*a) := by
  obtain ⟨hl, hp⟩ := List.pairwise_cons.mp hs.1
  have hk : (marks (a :: ws)).testBit (144*a) = true := by
    rw [marks_allbit (a :: ws) hs.1]
    exact decide_eq_true ⟨a,by simp,rfl⟩
  have hlo : ∀ j, j<144*a → (marks (a :: ws)).testBit j ≠ true := by
    intro j hj ht
    rw [marks_allbit (a :: ws) hs.1] at ht
    obtain ⟨l,hm,he⟩ := of_decide_eq_true ht
    rcases List.mem_cons.mp hm with rfl | hm
    · omega
    · have hlt := hl l hm
      omega
  obtain ⟨hRest,hPart⟩ := Front.MaskProof.peel _ _ hk hlo
  have he : (marks (a :: ws) &&& (marks (a :: ws)-1)) = marks ws := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [hRest,marks_allbit (a :: ws) hs.1,marks_allbit ws hp]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨hj,k,hm,hk'⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · omega
      · exact ⟨k,hm,hk'⟩
    · rintro ⟨k,hm,he'⟩
      have hlt := hl k hm
      exact ⟨by omega,k,List.mem_cons_of_mem _ hm,he'⟩
  exact ⟨he, by simpa only [he] using hPart⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem locate_marks : ∀ i : Fin 224, Carrier.locateM (2^(144*i.val)) = i.val := by
  decide +kernel

private theorem gather_aux (ws : List Nat) (hs : Valid ws) (code n : Nat)
    (hn : ws.length ≤ n) :
    Carrier.gatherM code n (marks ws) = ws.map (fun i => (i, get code (144*i) (2^144-1))) := by
  induction ws generalizing n with
  | nil =>
    cases n <;> rfl
  | cons a ws ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have hb : Nat.beq (marks (a :: ws)) 0 = false := Bool.eq_false_iff.mpr (fun he => by
        have h := Nat.eq_of_beq_eq_true he
        rw [marks_cons] at h
        have hpos : (0:Nat) < 2^(144*a) := Nat.two_pow_pos _
        omega)
      have htail : Valid ws :=
        ⟨(List.pairwise_cons.mp hs.1).2, fun j hj => hs.2 j (List.mem_cons_of_mem _ hj)⟩
      obtain ⟨hrest,hpart⟩ := marks_peel a ws hs
      have hl : Carrier.locateM (2^(144*a)) = a :=
        locate_marks ⟨a,hs.2 a (by simp)⟩
      have hn' : ws.length ≤ n := Nat.le_of_succ_le_succ hn
      simp only [Carrier.gatherM,hb,Bool.cond_false,List.map_cons]
      let rest := marks (a :: ws) &&& (marks (a :: ws)-1)
      let k := Carrier.locateM (marks (a :: ws) ^^^ rest)
      change (k, get code (144*k) (2^144-1)) :: Carrier.gatherM code n rest = _
      dsimp only [k,rest]
      rw [hrest,hpart,hl,ih htail n hn']

theorem gather_marks (ws : List Nat) (hs : Valid ws) (code : Nat) :
    Carrier.gatherM code 224 (marks ws) = ws.map (fun i => (i, get code (144*i) (2^144-1))) :=
  gather_aux ws hs code 224 (valid_len hs)

end KTen.Dense

namespace KTen.Dense
open Gate Front

private theorem td_pack_append (d : Nat) (as bs : List Nat) :
    packD d (as ++ bs) = packD d as + packD d bs * 2^(as.length*d) := by
  induction as with
  | nil => simp [packD]
  | cons x as ih =>
    change x + (packD d (as ++ bs) <<< d) =
      (x + (packD d as <<< d)) + packD d bs * 2^((as.length+1)*d)
    rw [ih, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.add_mul, Nat.mul_assoc,
      ← Nat.pow_add, Nat.succ_mul, Nat.add_assoc]

private theorem td_stretch (nx : Nat) (hn : 1 < nx) (xs : List Nat)
    (hl : xs.length ≤ nx-1) (hx : ∀ v ∈ xs, v < 2^144) :
    stretch nx xs.length (packD 144 xs) = packD (144*nx) xs := by
  let d := 144*nx
  let m := 144*(nx-1)
  have hd : 144 ≤ d := by dsimp [d]; omega
  have hdm : d = m+144 := by dsimp [d,m]; omega
  have hword : packD 144 xs < 2^m := by
    apply lt_of_lt_of_le (Gate.pack_lt _ hx)
    apply Nat.pow_le_pow_right (by decide)
    simpa [m, Nat.mul_comm] using Nat.mul_le_mul_right 144 hl
  have hxd : ∀ v ∈ xs, v < 2^d := fun v hv =>
    lt_of_lt_of_le (hx v hv) (Nat.pow_le_pow_right (by decide) hd)
  have hmask : (2:Nat)^144-1 < 2^d :=
    lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hd)
  change ((packD 144 xs * rep m xs.length) &&&
    (rep d xs.length * (2^144-1))) = packD d xs
  rw [Nat.mul_comm (rep d xs.length)]
  apply Nat.eq_of_testBit_eq
  intro p
  let j := p/d
  let r := Nat.mod p d
  have hr : r < d := Nat.mod_lt _ (by omega)
  have hp : p = j*d+r := by
    change p = (p/d)*d + (p % d)
    rw [Nat.mul_comm (p/d) d]
    exact (Nat.div_add_mod p d).symm
  rw [hp, Nat.testBit_and]
  by_cases hj : j < xs.length
  · let x := xs[j]'hj
    have hi : xs[j]? = some x := List.getElem?_eq_getElem hj
    rw [Gate.bit_mulrep _ _ _ hmask _ _ hj hr, Nat.testBit_two_pow_sub_one,
      Gate.pack_bit d hxd hi r hr]
    by_cases hs : r < 144
    · have hjm : j*144+r < m := by
        have hu := Nat.mul_le_mul_right 144 (show j+1 ≤ nx-1 by omega)
        rw [Nat.add_mul,Nat.one_mul] at hu
        dsimp [m]
        rw [Nat.mul_comm 144 (nx-1)]
        omega
      have e : j*d+r = j*m+(j*144+r) := by rw [hdm,Nat.mul_add,Nat.add_assoc]
      rw [e, Gate.bit_mulrep _ _ _ hword _ _ hj hjm, Gate.pack_bit 144 hx hi r hs]
      simp [hs]
    · have hz : x < 2^r := lt_of_lt_of_le (hx x (List.mem_of_getElem? hi))
        (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow hz]
      simp [hs]
  · have he : xs.length*d ≤ j*d+r := by
      have h := Nat.mul_le_mul_right d (show xs.length ≤ j by omega)
      omega
    have ht : (2:Nat)^(xs.length*d) ≤ 2^(j*d+r) := Nat.pow_le_pow_right (by decide) he
    have hb := Gate.mulrep_lt d xs.length (2^144-1) (by omega) hmask
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hb ht),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (Gate.pack_lt d hxd) ht)]
    simp

private theorem td_spread (nx fuel : Nat) (hn : 1 < nx) (xs : List Nat)
    (hf : xs.length ≤ fuel) (hx : ∀ v ∈ xs, v < 2^144) :
    spread nx fuel xs.length (packD 144 xs) = packD (144*nx) xs := by
  induction fuel generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [spread,packD]
    | cons v vs => simp at hf
  | succ fuel ih =>
    let m := nx-1
    by_cases ht : xs.length ≤ m
    · have hb : Nat.ble xs.length (Nat.sub nx 1) = true := Nat.ble_eq.mpr ht
      rw [spread, hb]
      exact td_stretch nx hn xs ht hx
    · have hb : Nat.ble xs.length m = false :=
        Bool.eq_false_iff.mpr (fun h => ht (Nat.ble_eq.mp h))
      let a := xs.take m
      let b := xs.drop m
      have ha : a.length = m := List.length_take_of_le (by omega)
      have hc : b.length = xs.length-m := List.length_drop
      have hd : b.length ≤ fuel := by
        rw [hc]
        have hm : 1 ≤ m := by dsimp [m]; omega
        omega
      have hxa : ∀ v ∈ a, v < 2^144 := fun v h => hx v (List.mem_of_mem_take h)
      have hxb : ∀ v ∈ b, v < 2^144 := fun v h => hx v (List.mem_of_mem_drop h)
      have hap : a ++ b = xs := List.take_append_drop _ _
      have hp (d : Nat) : packD d xs = packD d a + packD d b * 2^(m*d) := by
        rw [← hap, td_pack_append, ha]
      have hp144 : packD 144 xs = packD 144 a + packD 144 b * 2^(144*m) := by
        rw [Nat.mul_comm 144 m]
        exact hp 144
      have hal : packD 144 a < 2^(144*m) := by
        rw [Nat.mul_comm 144 m, ← ha]
        exact Gate.pack_lt 144 hxa
      have hlow : packD 144 xs &&& ((1 <<< (144*m))-1) = packD 144 a := by
        rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod,
          hp144,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hal]
      have hhigh : packD 144 xs >>> (144*m) = packD 144 b := by
        rw [Nat.shiftRight_eq_div_pow,hp144,
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hal,Nat.zero_add]
      have hs : 144*m*nx = m*(144*nx) := by ac_rfl
      have hwide : ∀ v ∈ a, v < 2^(144*nx) := fun v hv =>
        lt_of_lt_of_le (hxa v hv) (Nat.pow_le_pow_right (by decide) (by omega))
      have hAL : packD (144*nx) a < 2^(m*(144*nx)) := by
        rw [← ha]
        exact Gate.pack_lt (144*nx) hwide
      change spread nx (fuel+1) xs.length (packD 144 xs) = _
      rw [spread]
      change (bif Nat.ble xs.length m then _ else _) = _
      rw [hb]
      change (stretch nx m (packD 144 xs &&& ((1 <<< (144*m))-1)) |||
        (spread nx fuel (xs.length-m) (packD 144 xs >>> (144*m)) <<< (144*m*nx))) = _
      have hstr : stretch nx m (packD 144 a) = packD (144*nx) a := by
        simpa only [ha] using td_stretch nx hn a (by omega) hxa
      have hsp : spread nx fuel (xs.length-m) (packD 144 b) = packD (144*nx) b := by
        simpa only [hc] using ih b hd hxb
      rw [hlow,hhigh,hstr,hsp]
      rw [hs,hp (144*nx),Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt hAL,
        Nat.shiftLeft_eq,Nat.add_comm]

theorem tall_eq (nx : Nat) (hn : 0 < nx) (xs : List Nat)
    (hx : ∀ v ∈ xs, v < 2^144) :
    tall nx xs.length (packD 144 xs) = packD (144*nx) xs := by
  by_cases h : nx = 1
  · subst nx
    simp [tall]
  · have ht : 1 < nx := by omega
    have hb : Nat.ble nx 1 = false :=
      Bool.eq_false_iff.mpr (fun hp => by have := Nat.ble_eq.mp hp; omega)
    simpa only [tall,hb,Bool.cond_false] using td_spread nx xs.length ht xs (by omega) hx

end KTen.Dense

namespace KTen.Dense
open Front Front.Carrier Gate Fast

namespace Travel

theorem valid_tail {i : Nat} {ws : List Nat} (h : Valid (i::ws)) : Valid ws :=
  ⟨(List.pairwise_cons.mp h.1).2,fun a ha => h.2 a (List.mem_cons_of_mem i ha)⟩

theorem suffix_ok (ls : List Nat) {ws : List Nat} (h : Valid (ls ++ ws)) : Valid ws := by
  induction ls with
  | nil => exact h
  | cons i ls ih => exact ih (valid_tail h)

theorem cap (i : Nat) (ws : List Nat) (h : Valid (i::ws)) : i + ws.length ≤ 223 := by
  induction ws generalizing i with
  | nil =>
    have hi := h.2 i (by simp)
    simp only [List.length_nil]
    omega
  | cons j ws ih =>
    have hij : i < j := (List.pairwise_cons.mp h.1).1 j (by simp)
    have hb := ih j (valid_tail h)
    rw [List.length_cons]
    omega

theorem place (n : Nat) (ls : List Nat) (i : Nat) (rs : List Nat)
    (hp : Valid (n::(ls ++ i::rs))) : n+ls.length < i := by
  induction ls generalizing n with
  | nil => simpa only [List.length_nil,Nat.add_zero] using
      (show n < i from (List.pairwise_cons.mp hp.1).1 i (by simp))
  | cons j ls ih =>
    have hnj : n < j := (List.pairwise_cons.mp hp.1).1 j (by simp)
    have hj := ih j (valid_tail hp)
    rw [List.length_cons]
    omega

theorem rank_order (ls rs : List Nat) (i : Nat) (ls' rs' : List Nat) (j : Nat)
    (he : ls ++ i::rs = ls' ++ j::rs') (hp : Valid (ls ++ i::rs)) (hj : i ≤ j) :
    rs'.length ≤ rs.length ∧ i + rs.length ≤ j + rs'.length ∧
    (rs'.length = rs.length → i = j) := by
  induction ls generalizing ls' with
  | nil =>
    cases ls' with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at he
      rw [he.1,he.2]; simp
    | cons k ks =>
      simp only [List.nil_append,List.cons_append,List.cons.injEq] at he
      rw [he.2] at hp ⊢
      have h := place i ks j rs' hp
      rw [List.length_append,List.length_cons]
      omega
  | cons k ls ih =>
    cases ls' with
    | nil =>
      simp only [List.nil_append,List.cons_append,List.cons.injEq] at he
      have h := place k ls i rs hp
      omega
    | cons k' ks =>
      simp only [List.cons_append,List.cons.injEq] at he
      exact ih ks he.2 (valid_tail hp)

def gap (i r : Nat) := 223-i-r
-- A token started at lane i with r tokens above it.  The first s
-- stages have implemented precisely the low s bits of its displacement.
def pos (s i r : Nat) := i + gap i r % 2^s

theorem bound (s i : Nat) (r : List Nat) (h : Valid (i::r)) : pos s i r.length < 224 := by
  have hi := cap i r h
  unfold pos
  have hm := Nat.mod_le (gap i r.length) (2^s)
  unfold gap at *
  omega

theorem pos_mono (s : Nat) (ls rs : List Nat) (i : Nat) (ls' rs' : List Nat) (j : Nat)
    (he : ls ++ i::rs = ls' ++ j::rs') (hp : Valid (ls ++ i::rs)) (hj : i ≤ j)
    (hs : pos s i rs.length = pos s j rs'.length) : i = j ∧ rs.length = rs'.length := by
  obtain ⟨ha,hb,hc⟩ := rank_order ls rs i ls' rs' j he hp hj
  have hi := cap i rs (suffix_ok ls hp)
  have hk := cap j rs' (suffix_ok ls' (he ▸ hp))
  have hl : gap j rs'.length ≤ gap i rs.length := by unfold gap; omega
  have hm := Nat.mul_le_mul_left (2^s) (Nat.div_le_div_right (c:=2^s) hl)
  have ha0 := Nat.mod_add_div (gap i rs.length) (2^s)
  have hb0 := Nat.mod_add_div (gap j rs'.length) (2^s)
  unfold pos at hs
  unfold gap at *
  omega

theorem unique (s : Nat) (ls rs : List Nat) (i : Nat) (ls' rs' : List Nat) (j : Nat)
    (he : ls ++ i::rs = ls' ++ j::rs') (hp : Valid (ls ++ i::rs))
    (hs : pos s i rs.length = pos s j rs'.length) : i = j ∧ rs.length = rs'.length := by
  rcases Nat.le_total i j with h|h
  · exact pos_mono s ls rs i ls' rs' j he hp h hs
  · have h' := pos_mono s ls' rs' j ls rs i he.symm (he ▸ hp) h hs.symm
    exact ⟨h'.1.symm,h'.2.symm⟩

theorem step (s i r : Nat) :
    pos (s+1) i r = pos s i r + (if (gap i r).testBit s then 2^s else 0) := by
  have ht : (gap i r).testBit s = decide (gap i r / 2^s % 2 = 1) := by
    have h := Nat.testBit_shiftRight (gap i r) (i:=s) (j:=0)
    rw [Nat.add_zero,Nat.testBit_zero,Nat.shiftRight_eq_div_pow] at h
    exact h.symm
  unfold pos
  rw [Nat.pow_succ,Nat.mod_mul,ht,← Nat.add_assoc]
  rcases Nat.mod_two_eq_zero_or_one (gap i r / 2^s) with h|h <;> simp [h]

end Travel

namespace Travel

def Sparse (x : Nat) := ∀ j q : Nat, q < 144 → x.testBit (144*j+q) = true →
  j < 224 ∧ q = 0

theorem marker (j q : Nat) (hq : q < 144) :
    (rep 144 224).testBit (144*j+q) = decide (j < 224 ∧ q = 0) :=
  Dense.rep_bit j q hq

def pieces (x : Nat) := (List.range 224).map (fun i => if x.testBit (144*i) then 1 else 0)

theorem split_size (x : Nat) : (pieces x).length = 224 := by simp [pieces]

theorem split_get (x i : Nat) (hi : i < 224) :
    (pieces x)[i]? = some (if x.testBit (144*i) then 1 else 0) := by
  simp [pieces,hi]

theorem tiny (x n : Nat) (hn : n ∈ pieces x) : n ≤ 1 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hn
  split <;> decide

theorem in_range (xs : List Nat) (hx : ∀ n ∈ xs, n < 2^144)
    {j : Nat} (hj : xs.length ≤ j) (q : Nat) : (packD 144 xs).testBit (144*j+q) = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt 144 hx)
    (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (show xs.length*144 ≤ 144*j+q by omega)))

theorem unfold_sparse (x : Nat) (h : Sparse x) : x = packD 144 (pieces x) := by
  have hu : ∀ n ∈ pieces x, n < 2^144 := by
    intro n hn
    have ht := tiny x n hn
    omega
  apply Nat.eq_of_testBit_eq
  intro k
  let i := k/144
  let q := k % 144
  have hq : q < 144 := by dsimp [q]; omega
  rw [show k=144*i+q by dsimp [i,q]; omega]
  by_cases hi : i < 224
  · rw [Nat.mul_comm 144 i,pack_bit 144 hu (split_get x i hi) q hq,Nat.mul_comm i 144]
    by_cases h0 : q = 0
    · rw [h0,Nat.add_zero]
      cases x.testBit (144*i) <;> rfl
    · have h1 : x.testBit (144*i+q) = false := Bool.eq_false_iff.mpr fun e => h0 (h i q hq e).2
      rw [h1]
      split
      · exact Eq.symm (Bool.eq_false_iff.mpr fun e => h0 (Nat.testBit_one_eq_true_iff_self_eq_zero.mp e))
      · simp
  · rw [in_range _ hu (show (pieces x).length ≤ i by rw [split_size];omega)]
    exact Bool.eq_false_iff.mpr fun ht => hi (h i q hq ht).1

theorem fill_bit (x i q : Nat) (hs : Sparse x) (hq : q < 144) :
    (x*(2^144-1)).testBit (144*i+q) = x.testBit (144*i) := by
  let ys := (pieces x).map (fun y => y * (2^144-1))
  have hy : ∀ n ∈ ys, n < 2^144 := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hn
    have h := tiny x m hm
    omega
  conv => lhs; rw [unfold_sparse x hs,pack_scale]
  by_cases hi : i < 224
  · have he : ys[i]? = some ((if x.testBit (144*i) then 1 else 0)*(2^144-1)) := by
      simp only [ys,List.getElem?_map,split_get _ _ hi,Option.map_some]
    rw [Nat.mul_comm 144 i,pack_bit 144 hy he q hq,Nat.mul_comm i 144]
    cases x.testBit (144*i)
    · change (0*(2^144-1) : Nat).testBit q = false
      rw [Nat.zero_mul,Nat.zero_testBit]
    · change (1*(2^144-1) : Nat).testBit q = true
      rw [Nat.one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true hq]
  · rw [in_range _ hy (show ys.length ≤ i by simp only [ys,List.length_map,split_size]; omega)]
    exact Eq.symm (Bool.eq_false_iff.mpr fun ht => hi (hs i 0 (by decide) ht).1)

end Travel

namespace Travel

-- Track every payload bit, including the zeroes outside the moved lanes.
def Carries (ws : List Nat) (s v : Nat) (f : Nat → Nat → Nat) : Prop :=
  ∀ j q : Nat, q < 144 → (v.testBit (144*j+q) = true ↔
    ∃ (l : List Nat) (i : Nat) (r : List Nat), ws = l ++ i::r ∧
      j = pos s i r.length ∧ (f i r.length).testBit q = true)

def chunk (v i : Nat) := get v (144*i) (2^144-1)

theorem chunk_bit (v i q : Nat) (hq : q < 144) :
    (chunk v i).testBit q = v.testBit (144*i+q) := by
  change ((v >>> (144*i)) &&& (2^144-1)).testBit _ = _
  rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
    decide_eq_true hq,Bool.and_true]

theorem marks_sparse (ws : List Nat) (hs : Valid ws) : Sparse (marks ws) := by
  intro j q hq he
  rw [Dense.marks_bit _ hs _ _ hq,decide_eq_true_eq] at he
  exact ⟨hs.2 _ he.2,he.1⟩

theorem enter (ws : List Nat) (hs : Valid ws) (v : Nat) (f : Nat → Nat → Nat)
    (hf : ∀ (l : List Nat) (i : Nat) (r : List Nat),
      ws = l ++ i::r → chunk v i = f i r.length) :
    Carries ws 0 (v &&& (marks ws * (2^144-1))) f := by
  intro j q hq
  rw [Nat.testBit_and,fill_bit _ _ _ (marks_sparse _ hs) hq,Bool.and_eq_true_iff]
  have hm : (marks ws).testBit (144*j) = decide (j ∈ ws) := by
    simpa only [Nat.add_zero,true_and] using Dense.marks_bit _ hs j 0 (by decide)
  rw [hm,decide_eq_true_eq,← chunk_bit _ _ _ hq]
  constructor
  · rintro ⟨hv,hj⟩
    obtain ⟨l,r,h⟩ := List.mem_iff_append.mp hj
    exact ⟨l,j,r,h,by rw [pos,Nat.pow_zero,Nat.mod_one,Nat.add_zero],by rwa [← hf l j r h]⟩
  · rintro ⟨l,i,r,h,hj,hv⟩
    rw [pos,Nat.pow_zero,Nat.mod_one,Nat.add_zero] at hj
    rw [hj]
    exact ⟨by rwa [hf l i r h],by rw [h]; simp⟩

def Car (ws : List Nat) (code s : Nat) (p : Nat × Nat) :=
  Carries ws s p.1 (fun i _ => chunk code i) ∧ Carries ws s p.2 gap

theorem start (ws : List Nat) (hs : Valid ws) (code : Nat) :
    Car ws code 0 (beginAt code (marks ws)) := by
  constructor
  · exact enter ws hs code (fun i _ => chunk code i) (fun _ _ _ _ => rfl)
  · exact enter ws hs ((rep 144 224 ^^^ marks ws) / (2^144-1)) gap (by
      intro l i r h
      subst ws
      exact gap_digit l r i hs)

theorem given (s v : Nat) (ws : List Nat) (hs : Valid ws)
    (hc : Carries ws s v gap) (l : List Nat) (i : Nat) (r : List Nat)
    (hw : ws = l ++ i::r) (q : Nat) (hq : q < 144) :
    v.testBit (144*pos s i r.length+q) = (gap i r.length).testBit q := by
  apply Bool.eq_iff_iff.mpr
  rw [hc _ _ hq]
  constructor
  · rintro ⟨l',j,r',he,hp,hbit⟩
    obtain ⟨heq,hr⟩ := unique s l r i l' r' j (hw.symm.trans he) (hw ▸ hs) hp
    rwa [heq,hr]
  · exact fun h => ⟨l,i,r,hw,rfl,h⟩

def choose (s v : Nat) :=
  ((v >>> s) &&& rep 144 224) * (2^144-1)

theorem chosen (s v : Nat) (ws : List Nat) (hs : Valid ws)
    (hc : Carries ws s v gap) (l : List Nat) (i : Nat) (r : List Nat)
    (hw : ws = l ++ i::r) (q : Nat) (hq : q < 144) (hs0 : s < 144) :
    (choose s v).testBit (144*pos s i r.length+q) = (gap i r.length).testBit s := by
  have ht : Sparse ((v >>> s) &&& rep 144 224) := by
    intro a b hb h
    rw [Nat.testBit_and,Bool.and_eq_true_iff,marker a b hb,decide_eq_true_eq] at h
    exact h.2
  have hb : pos s i r.length < 224 := bound s i r (suffix_ok l (hw ▸ hs))
  have hp : (rep 144 224).testBit (144*pos s i r.length) = true := by
    simpa [hb] using marker (pos s i r.length) 0 (by decide)
  unfold choose
  rw [fill_bit _ _ _ ht hq,Nat.testBit_and,hp,Bool.and_true,Nat.testBit_shiftRight,Nat.add_comm s]
  exact given s v ws hs hc l i r hw s hs0

end Travel

namespace Travel

theorem advance_at (n m j q s : Nat) (hq : q < 144) :
    (advance n m (Nat.shiftLeft 144 s)).testBit (144*j+q) = true ↔
    (n.testBit (144*j+q) = true ∧ m.testBit (144*j+q) = false) ∨
    (∃ u, j = u+2^s ∧ n.testBit (144*u+q) = true ∧ m.testBit (144*u+q) = true) := by
  have hs : Nat.shiftLeft 144 s = 144*2^s := Nat.shiftLeft_eq _ _
  change ((n ^^^ (n &&& m)) ||| ((n &&& m) <<< (Nat.shiftLeft 144 s))).testBit _ = true ↔ _
  rw [Nat.testBit_or,Bool.or_eq_true]
  apply or_congr
  · rw [Nat.testBit_xor,Nat.testBit_and]
    cases n.testBit (144*j+q) <;> cases m.testBit (144*j+q) <;> decide
  · rw [Nat.testBit_shiftLeft,hs,Bool.and_eq_true_iff,decide_eq_true_eq,Nat.testBit_and,Bool.and_eq_true_iff]
    constructor
    · rintro ⟨h,t⟩
      refine ⟨j-2^s,by omega,?_⟩
      rwa [show 144*(j-2^s)+q=144*j+q-144*2^s by omega]
    · rintro ⟨x,hx,he⟩
      exact ⟨by omega,by rwa [show 144*j+q-144*2^s=144*x+q by omega]⟩

theorem advance_good (ws : List Nat) (hs : Valid ws) (s : Nat) (hs0 : s < 144)
    (n v : Nat) (f : Nat → Nat → Nat)
    (hc : Carries ws s n f) (hg : Carries ws s v gap) :
    Carries ws (s+1) (advance n (choose s v) (Nat.shiftLeft 144 s)) f := by
  intro j q hq
  rw [advance_at _ _ _ _ _ hq]
  constructor
  · rintro (⟨hx,hm⟩|⟨u,hu,hx,hm⟩)
    · obtain ⟨l,i,r,hw,he,hb⟩ := (hc j q hq).mp hx
      rw [he,chosen s v ws hs hg l i r hw q hq hs0] at hm
      exact ⟨l,i,r,hw,by rw [step,hm]; simpa using he,hb⟩
    · obtain ⟨l,i,r,hw,he,hb⟩ := (hc u q hq).mp hx
      rw [he,chosen s v ws hs hg l i r hw q hq hs0] at hm
      exact ⟨l,i,r,hw,by rw [hu,he,step,hm]; rfl,hb⟩
  · rintro ⟨l,i,r,hw,he,hb⟩
    have hn := (hc _ _ hq).mpr ⟨l,i,r,hw,rfl,hb⟩
    have hm := chosen s v ws hs hg l i r hw q hq hs0
    cases hv : (gap i r.length).testBit s
    · left
      rw [he,step,hv]
      exact ⟨hn,hm.trans hv⟩
    · right
      exact ⟨pos s i r.length,by rw [he,step,hv]; rfl,hn,hm.trans hv⟩

-- This iteration is definitionally the eight cascaded moves in route.
def run (p : Nat × Nat) : Nat → Nat × Nat
  | 0 => p
  | s+1 => cycle s (run p s)

theorem run_good (ws : List Nat) (hs : Valid ws) (code : Nat)
    (s : Nat) (hs0 : s ≤ 8) :
    Car ws code s (run (beginAt code (marks ws)) s) := by
  induction s with
  | zero => exact start _ hs _
  | succ s ih =>
    have hp := ih (by omega)
    exact ⟨advance_good ws hs s (by omega) _ _ _ hp.1 hp.2,
      advance_good ws hs s (by omega) _ _ _ hp.2 hp.2⟩

theorem finish (ws : List Nat) (hs : Valid ws) (l : List Nat) (i : Nat) (r : List Nat)
    (hw : ws = l ++ i::r) :
    pos 8 i r.length = 224-ws.length+l.length := by
  have h := cap i r (suffix_ok l (hw ▸ hs))
  have hm : gap i r.length < 2^8 := by unfold gap; omega
  rw [hw,List.length_append,List.length_cons]
  have hl : (l++i::r).length ≤ 224 := by
    cases hx : l++i::r with
    | nil => simp
    | cons j js =>
      have hcw : Valid (j::js) := (hw.trans hx) ▸ hs
      have ht := cap j js hcw
      rw [List.length_cons]
      omega
  rw [List.length_append,List.length_cons] at hl
  unfold pos
  rw [Nat.mod_eq_of_lt hm]
  unfold gap
  omega

end Travel

namespace Travel

theorem chunk_small (v i : Nat) : chunk v i < 2^144 := by
  change ((v >>> (144*i)) &&& (2^144-1)) < _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem pack_at (ws : List Nat) (code j q : Nat) (hq : q < 144) :
    (packD 144 (ws.map (chunk code))).testBit (144*j+q) = true ↔
    ∃ (l : List Nat) (i : Nat) (r : List Nat), ws = l ++ i::r ∧ j = l.length ∧
      (chunk code i).testBit q = true := by
  have hb : ∀ n ∈ ws.map (chunk code), n < 2^144 := by
    intro n hn
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hn
    exact chunk_small _ _
  constructor
  · intro h
    have hj : j < ws.length := by
      by_contra he
      have hn : (ws.map (chunk code)).length ≤ j := by rw [List.length_map];omega
      rw [in_range _ hb hn] at h
      contradiction
    have hg : (ws.map (chunk code))[j]? = some (chunk code ws[j]) := by
      rw [List.getElem?_map,List.getElem?_eq_getElem hj];rfl
    refine ⟨ws.take j,ws[j],ws.drop (j+1),?_,?_,?_⟩
    · conv => lhs; rw [← List.take_append_drop j ws,List.drop_eq_getElem_cons hj]
    · simp [List.length_take,Nat.min_eq_left hj.le]
    · rwa [Nat.mul_comm 144 j,pack_bit _ hb hg _ hq] at h
  · rintro ⟨l,i,r,hw,rfl,hv⟩
    have hg : (ws.map (chunk code))[l.length]? = some (chunk code i) := by
      rw [List.getElem?_map,hw,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
      rfl
    rw [Nat.mul_comm 144 _,pack_bit _ hb hg _ hq]
    exact hv

theorem compress_marks (ws : List Nat) (hs : Valid ws) (code : Nat) :
    compress (code,marks ws) = (ws.length,packD 144 (ws.map (chunk code))) := by
  refine Prod.ext (count_marks ws hs) ?_
  have hc : Carries ws 8 (route (beginAt code (marks ws))).1
      (fun i _ => chunk code i) := (run_good ws hs code 8 (by decide)).1
  change ((route (beginAt code (marks ws))).1 >>> (144*(224-(Nat.mod (marks ws) 257)))) =
    packD 144 (ws.map (chunk code))
  rw [count_marks _ hs]
  apply Nat.eq_of_testBit_eq
  intro k
  let j := k/144
  let q := k % 144
  have hq : q < 144 := by dsimp [q]; omega
  apply Bool.eq_iff_iff.mpr
  rw [show k=144*j+q by dsimp [j,q];omega,
    Nat.testBit_shiftRight,show 144*(224-ws.length)+(144*j+q) = 144*(224-ws.length+j)+q by omega,
    hc _ _ hq,pack_at ws code j q hq]
  constructor <;> rintro ⟨l,i,r,hw,he,hq0⟩
  · rw [finish _ hs l i r hw] at he
    exact ⟨l,i,r,hw,by omega,hq0⟩
  · exact ⟨l,i,r,hw,by rw [finish _ hs l i r hw,he],hq0⟩

end Travel

def Visible (p : Nat × Nat) : Prop :=
  ∀ i, p.2.testBit i = true → (rep 144 224).testBit i = true

def samples (p : Nat × Nat) := (view p).map Prod.snd

theorem compress_eq (p : Nat × Nat) (hp : Visible p) :
    compress p = ((samples p).length,packD 144 (samples p)) ∧
    (∀ v ∈ samples p, v < 2^144) := by
  rcases p with ⟨code,z⟩
  obtain ⟨ws,hv,he⟩ := marks_of z hp
  subst z
  have hs : samples (code,marks ws) = ws.map (Travel.chunk code) := by
    change (gatherM code 224 (marks ws)).map Prod.snd = _
    rw [gather_marks ws hv code,List.map_map]
    rfl
  rw [hs,List.length_map]
  refine ⟨Travel.compress_marks _ hv _,?_⟩
  intro v hm
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
  exact Travel.chunk_small _ _

theorem packedVia_eq (g : F) (nx n xy w low hi mask : Nat)
    (zs : List Nat) (hz : ∀ u ∈ zs, u < 2^144) (k : Nat) :
    packedVia g nx n xy w low hi mask zs.length (packD 144 zs) k =
      via g nx n xy w low hi mask zs k := by
  induction zs generalizing k with
  | nil => rfl
  | cons a zs ih =>
    have ha := hz a (by simp)
    have hb : Nat.land (packD 144 (a::zs)) (2^144-1) = a := by
      change (a + (packD 144 zs <<< 144)) &&& (2^144-1) = _
      rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftLeft_eq,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ha]
    have hc : Nat.shiftRight (packD 144 (a::zs)) 144 = packD 144 zs := by
      change (a + (packD 144 zs <<< 144)) >>> 144 = _
      rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt ha,Nat.zero_add]
    rw [List.length_cons,packedVia,via]
    simp only [hb,hc,ih (fun u hu => hz u (List.mem_cons_of_mem _ hu))]

theorem prepareDense_eq (xs ys : List Nat) (hy : ∀ u ∈ ys, u < 2^144) :
    prepareDense xs.length ys.length (packD 144 xs)
      (tall xs.length ys.length (packD 144 ys)) = prepare xs ys := by
  by_cases h : xs.length = 0
  · unfold prepareDense prepare
    simp only [h,Gate.rep_zero,Nat.mul_eq,Nat.mul_zero]
  · rw [tall_eq xs.length (Nat.pos_of_ne_zero h) ys hy]
    rfl

theorem dense_eq (a b c : Nat × Nat) (ha : Visible a) (hb : Visible b) (hc : Visible c) (g : F) :
    dense a b c g = Fast.staged (samples a) (samples b) (samples c) g := by
  obtain ⟨x,_⟩ := compress_eq a ha
  obtain ⟨y,hy⟩ := compress_eq b hb
  obtain ⟨z,hz⟩ := compress_eq c hc
  unfold dense
  simp only [x,y,z,prepareDense_eq _ _ hy,packedVia_eq _ _ _ _ _ _ _ _ _ hz]
  rfl

private theorem mask_good (a b c x y z : Nat) :
    ∀ i, (decidePairs a b c x y z).testBit i = true → (rep 144 224).testBit i = true := by
  intro i h
  unfold decidePairs at h
  dsimp only at h
  rw [Nat.xor_eq,Nat.testBit_xor,Nat.land_eq,Nat.testBit_and] at h
  cases ht : (rep 144 224).testBit i with
  | false => rw [ht] at h; contradiction
  | true => rfl

private theorem strict_reduce {α : Type} (x : Nat) (f : Nat → α) : strict x f = f x := by
  cases x <;> rfl

theorem visible (i j t u : Nat) : Visible (bound i j t u) := by
  unfold bound stored
  simp only [strict_reduce]
  intro k hk
  unfold tableCore at hk
  dsimp only at hk
  rw [Nat.land_eq,Nat.testBit_and,Bool.and_eq_true_iff] at hk
  exact mask_good _ _ _ _ _ _ k hk.2

theorem view_eq (i j t u : Nat) : view (bound i j t u) = Batch.rawPair i j t u := by
  unfold bound Batch.rawPair stored poolF
  simp only [strict_reduce]
  rfl

-- Compression changes neither the original order nor the hit callback.
theorem joined_eq (i j k x y z : Nat) : joined i j k x y z = Batch.simple i j k x y z := by
  unfold joined
  simp only [dense_eq _ _ _ (visible j k x 0) (visible k i y 0) (visible i j z 1),samples,view_eq]
  rfl

end KTen.Dense

namespace KTen.Batch
open Front

def one (i j k : Nat) (t : Packed) : Bool :=
  forceN t.1 fun x => forceN t.2.1 fun y => forceN t.2.2 fun z =>
    Dense.joined i j k x y z

def raw (i j k : Nat) :=
  (Reject.upper i j k).all (one i j k)

def check (w : Packed) :=
  forceN w.1 fun i => forceN w.2.1 fun j => forceN w.2.2 fun k => raw i j k

theorem one_eq (i j k : Nat) (t : Packed) :
    one i j k t = checkTop (farPack (i,j,k)) t (graphs (i,j,k)) := by
  unfold one
  simp only [forceN_eq,Dense.joined_eq]
  unfold simple
  rfl

theorem check_eq (w : Packed) : check w = run w := by
  rcases w with ⟨i,j,k⟩
  unfold check
  simp only [forceN_eq]
  unfold raw run
  rw [Reject.upper_eq,Speed.upper_eq]
  have h := funext (one_eq i j k)
  rw [h]
  rfl

def load (i j p n : Nat) := (((IndexCache.cachedBatchIds i j).drop p).take n).all check


def tail (i j p : Nat) := ((IndexCache.cachedBatchIds i j).drop p).all check

def batch (i a n : Nat) := (List.range' a n).all fun j => tail i j 0

theorem loaded {i j p n : Nat} (h : load i j p n = true) : cut i j p n = true := by
  unfold load at h
  simp only [IndexCache.cachedBatch_eq, funext check_eq] at h
  exact h

theorem completed {i j p : Nat} (h : tail i j p = true) : rest i j p = true := by
  unfold tail at h
  simp only [IndexCache.cachedBatch_eq, funext check_eq] at h
  exact h

theorem batched {i a n : Nat} (h : batch i a n = true) : many i a n = true := by
  unfold batch tail at h
  simp only [IndexCache.cachedBatch_eq, funext check_eq] at h
  exact h

end KTen.Batch
