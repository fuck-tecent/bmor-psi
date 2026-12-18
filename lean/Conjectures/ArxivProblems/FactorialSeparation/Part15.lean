import Conjectures.ArxivProblems.FactorialSeparation.Part14

namespace FactorialSeparation
open Nat

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7159Check1536 : maskChunkCheck 7159 mask7159 1536 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7159Check2048 : maskChunkCheck 7159 mask7159 2048 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7159Check2560 : maskChunkCheck 7159 mask7159 2560 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7159Check3072 : maskChunkCheck 7159 mask7159 3072 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7159Check3584 : maskChunkCheck 7159 mask7159 3584 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7159Check4096 : maskChunkCheck 7159 mask7159 4096 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7159Check4608 : maskChunkCheck 7159 mask7159 4608 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7159Check5120 : maskChunkCheck 7159 mask7159 5120 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7159Check5632 : maskChunkCheck 7159 mask7159 5632 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7159Check6144 : maskChunkCheck 7159 mask7159 6144 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7159Check6656 : maskChunkCheck 7159 mask7159 6656 503 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7159Correct : maskCertificate 7159 mask7159 := by
  intro t
  have htop := t.isLt
  change mask7159.testBit (t.val*t.val % 7159) = true
  by_cases hb3584 : t.val < 3584
  ·
    by_cases hb1536 : t.val < 1536
    ·
      by_cases hb512 : t.val < 512
      ·
        exact maskChunk_correct mask7159Check0 (by omega) (by omega)
      ·
        by_cases hb1024 : t.val < 1024
        ·
          exact maskChunk_correct mask7159Check512 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7159Check1024 (by omega) (by omega)
    ·
      by_cases hb2560 : t.val < 2560
      ·
        by_cases hb2048 : t.val < 2048
        ·
          exact maskChunk_correct mask7159Check1536 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7159Check2048 (by omega) (by omega)
      ·
        by_cases hb3072 : t.val < 3072
        ·
          exact maskChunk_correct mask7159Check2560 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7159Check3072 (by omega) (by omega)
  ·
    by_cases hb5120 : t.val < 5120
    ·
      by_cases hb4096 : t.val < 4096
      ·
        exact maskChunk_correct mask7159Check3584 (by omega) (by omega)
      ·
        by_cases hb4608 : t.val < 4608
        ·
          exact maskChunk_correct mask7159Check4096 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7159Check4608 (by omega) (by omega)
    ·
      by_cases hb6144 : t.val < 6144
      ·
        by_cases hb5632 : t.val < 5632
        ·
          exact maskChunk_correct mask7159Check5120 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7159Check5632 (by omega) (by omega)
      ·
        by_cases hb6656 : t.val < 6656
        ·
          exact maskChunk_correct mask7159Check6144 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7159Check6656 (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def mask7177 : ℕ := 3006312855386124679261117580062122138080666631799800092368694511476743382069855617825114935151830492300405380321966394989258323251311884923144845079944341400218167044589338106681045407963285564962204479256222101751254173449262465215336320730926189849894196319802723909787854087011286088908950261247241476764955422554520893158226936178996082098031967507714834171154472165597171105650822025909326027105510832653910337278671928280206401006449774965653316973766625195991126821169145630005320767107919950605826854509297277080239054723114816539119271616492517666087330960641993796757452451590157728733760045692975456292407076521137381894675627707396715680343288081449262582386929991612456694887831311293117890546367783855480037561942906752903289279386040388153045545635026393097556275940246953444088350731568622466255660283151683827331488192097692319732677387508520995718862449770367692327275882862691329547339152492078682716510008389872039685104224265624372649028151894746723910309390803753946286104768008008528432380356744872901829370468466354339040624991626629757017687930726942109589847156894362814802555899718625634936299388854381780579772204173384250541843618345240173665323343017480281337193245424181649095136586353632570012025946328578678099914926806915780654364936033555901962792050500891807119297911311836478575582111887767565588245900881364497582914135420990498564874539826628248580757780672534747007806224480448584125626648723291043224791029481871200702340012084932480145128473528256817428976510782775204171020098631336199294815154343421876231830260284349932269069544448679744512182921206963408858636903726530921038526107243965159751811199676219603765259988077128447235933293298377811736800278456986519237360584469907416033097124444921758749220899752059500153137081748223362951458938650813164483225719881626485444215012234775673644169121559970344838096747391373591860415544307285688843550797529372420902976106264203474221743345791351980300308509484272595284264591052278428528311906625577852327286841093662655342514551149282297963817825467640631558656924033701321376129230869143584097558150436634688354887832604623763074230389712774680440607430057665067999

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7177Check0 : maskChunkCheck 7177 mask7177 0 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7177Check512 : maskChunkCheck 7177 mask7177 512 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7177Check1024 : maskChunkCheck 7177 mask7177 1024 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7177Check1536 : maskChunkCheck 7177 mask7177 1536 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7177Check2048 : maskChunkCheck 7177 mask7177 2048 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7177Check2560 : maskChunkCheck 7177 mask7177 2560 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7177Check3072 : maskChunkCheck 7177 mask7177 3072 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7177Check3584 : maskChunkCheck 7177 mask7177 3584 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7177Check4096 : maskChunkCheck 7177 mask7177 4096 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7177Check4608 : maskChunkCheck 7177 mask7177 4608 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7177Check5120 : maskChunkCheck 7177 mask7177 5120 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7177Check5632 : maskChunkCheck 7177 mask7177 5632 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7177Check6144 : maskChunkCheck 7177 mask7177 6144 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7177Check6656 : maskChunkCheck 7177 mask7177 6656 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7177Check7168 : maskChunkCheck 7177 mask7177 7168 9 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7177Correct : maskCertificate 7177 mask7177 := by
  intro t
  have htop := t.isLt
  change mask7177.testBit (t.val*t.val % 7177) = true
  by_cases hb3584 : t.val < 3584
  ·
    by_cases hb1536 : t.val < 1536
    ·
      by_cases hb512 : t.val < 512
      ·
        exact maskChunk_correct mask7177Check0 (by omega) (by omega)
      ·
        by_cases hb1024 : t.val < 1024
        ·
          exact maskChunk_correct mask7177Check512 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7177Check1024 (by omega) (by omega)
    ·
      by_cases hb2560 : t.val < 2560
      ·
        by_cases hb2048 : t.val < 2048
        ·
          exact maskChunk_correct mask7177Check1536 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7177Check2048 (by omega) (by omega)
      ·
        by_cases hb3072 : t.val < 3072
        ·
          exact maskChunk_correct mask7177Check2560 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7177Check3072 (by omega) (by omega)
  ·
    by_cases hb5632 : t.val < 5632
    ·
      by_cases hb4608 : t.val < 4608
      ·
        by_cases hb4096 : t.val < 4096
        ·
          exact maskChunk_correct mask7177Check3584 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7177Check4096 (by omega) (by omega)
      ·
        by_cases hb5120 : t.val < 5120
        ·
          exact maskChunk_correct mask7177Check4608 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7177Check5120 (by omega) (by omega)
    ·
      by_cases hb6656 : t.val < 6656
      ·
        by_cases hb6144 : t.val < 6144
        ·
          exact maskChunk_correct mask7177Check5632 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7177Check6144 (by omega) (by omega)
      ·
        by_cases hb7168 : t.val < 7168
        ·
          exact maskChunk_correct mask7177Check6656 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7177Check7168 (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def mask7187 : ℕ := 959072835739073763242207053426742972232249803066105594953060674170308461563470048796171964881936076103714206197358809096851790125942989736260914073260011254852317002567482775418019884301201931040556981359771387811173105882269106768813820417265129744540835047403718884265258578552441272943472796718594335075130206847271843459701445808957496481401497606575075122578297384025429747800297171733863673216660417413890158637626964396014075084449963215495427716576444976676803093807284347171222837770012248320615156203602942659925807474874335662254481539950820429466634760354471793140661736764756314022960319811411317173706656260208305797477143185137936899388204146424599738486323834617473965164294903877199578926451145337689804755186049494750355805053846746380587048172241175790934283907589496281478100046574320924155600965471142433457246022761181235821956256249072286857363863841727479383307816251289395863411440822421785783957563353802294172533061050842710810315564037381701756367353955623122691564064365530512033263368381863877078321419357103164096376300494518750182493144996915619278366676412035632002118764295987469677847175041883255494565104449299568809505287795837439090346731802079726544323060288873521819240901937659190481494934052465126465156695095657996737262150317018578720815074391416274279670330795341454919405369857204471388281113094596373646673408136397891462881537163539114006424682017893796272874071857203764001361062051711901139746632745976259773156352767938895835625205841694009151479344162034693649857870259139581749652027345442838034442813250880555995147472566591491595209235135761156136689251090551991129673354709289662165706628332677968706201022065499810625385672168503822441937795385354120408220962384499234301223981493113389626865941892987481837762579127779498094958206918610054062449362043759155115908415948075387355937302238190894410761715228061903502435338985669434208195067864353531276696253504201162767167393019391448470818444549232989030448080181555865856110195418654644908530475547587629526441411491355441188137312774933155923812101983229475199072971354290321765265537742241688696159118188061519119688269682213153782851502612099989968539

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7187Check0 : maskChunkCheck 7187 mask7187 0 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7187Check512 : maskChunkCheck 7187 mask7187 512 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7187Check1024 : maskChunkCheck 7187 mask7187 1024 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7187Check1536 : maskChunkCheck 7187 mask7187 1536 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7187Check2048 : maskChunkCheck 7187 mask7187 2048 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7187Check2560 : maskChunkCheck 7187 mask7187 2560 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7187Check3072 : maskChunkCheck 7187 mask7187 3072 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7187Check3584 : maskChunkCheck 7187 mask7187 3584 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7187Check4096 : maskChunkCheck 7187 mask7187 4096 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7187Check4608 : maskChunkCheck 7187 mask7187 4608 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7187Check5120 : maskChunkCheck 7187 mask7187 5120 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7187Check5632 : maskChunkCheck 7187 mask7187 5632 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7187Check6144 : maskChunkCheck 7187 mask7187 6144 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7187Check6656 : maskChunkCheck 7187 mask7187 6656 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7187Check7168 : maskChunkCheck 7187 mask7187 7168 19 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7187Correct : maskCertificate 7187 mask7187 := by
  intro t
  have htop := t.isLt
  change mask7187.testBit (t.val*t.val % 7187) = true
  by_cases hb3584 : t.val < 3584
  ·
    by_cases hb1536 : t.val < 1536
    ·
      by_cases hb512 : t.val < 512
      ·
        exact maskChunk_correct mask7187Check0 (by omega) (by omega)
      ·
        by_cases hb1024 : t.val < 1024
        ·
          exact maskChunk_correct mask7187Check512 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7187Check1024 (by omega) (by omega)
    ·
      by_cases hb2560 : t.val < 2560
      ·
        by_cases hb2048 : t.val < 2048
        ·
          exact maskChunk_correct mask7187Check1536 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7187Check2048 (by omega) (by omega)
      ·
        by_cases hb3072 : t.val < 3072
        ·
          exact maskChunk_correct mask7187Check2560 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7187Check3072 (by omega) (by omega)
  ·
    by_cases hb5632 : t.val < 5632
    ·
      by_cases hb4608 : t.val < 4608
      ·
        by_cases hb4096 : t.val < 4096
        ·
          exact maskChunk_correct mask7187Check3584 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7187Check4096 (by omega) (by omega)
      ·
        by_cases hb5120 : t.val < 5120
        ·
          exact maskChunk_correct mask7187Check4608 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7187Check5120 (by omega) (by omega)
    ·
      by_cases hb6656 : t.val < 6656
      ·
        by_cases hb6144 : t.val < 6144
        ·
          exact maskChunk_correct mask7187Check5632 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7187Check6144 (by omega) (by omega)
      ·
        by_cases hb7168 : t.val < 7168
        ·
          exact maskChunk_correct mask7187Check6656 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7187Check7168 (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def mask7193 : ℕ := 168250576551670716611492007887594972970988867493412795557669858968677111826659713734361896811774674062645664001160861269219496643788218021822626041896399418517528469448906851419635220599596628574769600272028889515587198758288622904687706142382838119588565270913480244231835252496316499026668604469121861158516232063370085068784036841626691015831442239511709978064152550404512606561310981937455668486838875495575801864297397336995198815881337467061744553634020115774947029084382079494342903420049576611274726691117925511980060660154709293357784776955509238303015575799230619245421951291724436258648815036040557014913806784528711157668147871772833209561101987449695694465312311207190452618457141089129528223767352697849098110926595540308322826562767635749763389681345476593777422960005159244646496692065301435099240569210343094217288198512688533006936792377109068361117005917679023427660145792750508974784692199017281641130006225504089978898636995580923029150234513405036679409959405976446620774287034652881752917025816537694271266246153752611807678812214182665052813419611018146017478403544106877716760099054927049638824969491815181268274843397949066673247311796893374519937930370402241900745133496764971175836896006057857928789512681723428289601262806173297494696692250115617431574461926155867220473696953691341670286828310727583661666440500051522102940078833077002669606692542013123661007809552744274196797761881931270021248206685037043117632618690286044844934828748425235026239722448927238135168364968720979252531042344887628010354975855169498278239137329352493921458154844863971631655451565938993084516266151423490328040432996976975035332532546287946864552723689059159761188225163121212766591101370872674665377251167349039066882400690134918026315335824884238641775292543693818179431993796705086127942222670264247286592634623967755723720109959098499459793503806645134724323007586124913941866762414229809339330930302125048088682612460459440350584512286707317388798953719665559524322784415674253174115818978478606462229930339735490986170763791165032569464372765608824780821680262609936388562299461636054339068726485738624063664843305856535706244784836250131128902551

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7193Check0 : maskChunkCheck 7193 mask7193 0 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7193Check512 : maskChunkCheck 7193 mask7193 512 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7193Check1024 : maskChunkCheck 7193 mask7193 1024 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7193Check1536 : maskChunkCheck 7193 mask7193 1536 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7193Check2048 : maskChunkCheck 7193 mask7193 2048 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7193Check2560 : maskChunkCheck 7193 mask7193 2560 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7193Check3072 : maskChunkCheck 7193 mask7193 3072 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7193Check3584 : maskChunkCheck 7193 mask7193 3584 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7193Check4096 : maskChunkCheck 7193 mask7193 4096 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7193Check4608 : maskChunkCheck 7193 mask7193 4608 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7193Check5120 : maskChunkCheck 7193 mask7193 5120 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7193Check5632 : maskChunkCheck 7193 mask7193 5632 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7193Check6144 : maskChunkCheck 7193 mask7193 6144 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7193Check6656 : maskChunkCheck 7193 mask7193 6656 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7193Check7168 : maskChunkCheck 7193 mask7193 7168 25 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7193Correct : maskCertificate 7193 mask7193 := by
  intro t
  have htop := t.isLt
  change mask7193.testBit (t.val*t.val % 7193) = true
  by_cases hb3584 : t.val < 3584
  ·
    by_cases hb1536 : t.val < 1536
    ·
      by_cases hb512 : t.val < 512
      ·
        exact maskChunk_correct mask7193Check0 (by omega) (by omega)
      ·
        by_cases hb1024 : t.val < 1024
        ·
          exact maskChunk_correct mask7193Check512 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7193Check1024 (by omega) (by omega)
    ·
      by_cases hb2560 : t.val < 2560
      ·
        by_cases hb2048 : t.val < 2048
        ·
          exact maskChunk_correct mask7193Check1536 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7193Check2048 (by omega) (by omega)
      ·
        by_cases hb3072 : t.val < 3072
        ·
          exact maskChunk_correct mask7193Check2560 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7193Check3072 (by omega) (by omega)
  ·
    by_cases hb5632 : t.val < 5632
    ·
      by_cases hb4608 : t.val < 4608
      ·
        by_cases hb4096 : t.val < 4096
        ·
          exact maskChunk_correct mask7193Check3584 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7193Check4096 (by omega) (by omega)
      ·
        by_cases hb5120 : t.val < 5120
        ·
          exact maskChunk_correct mask7193Check4608 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7193Check5120 (by omega) (by omega)
    ·
      by_cases hb6656 : t.val < 6656
      ·
        by_cases hb6144 : t.val < 6144
        ·
          exact maskChunk_correct mask7193Check5632 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7193Check6144 (by omega) (by omega)
      ·
        by_cases hb7168 : t.val < 7168
        ·
          exact maskChunk_correct mask7193Check6656 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7193Check7168 (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def mask7207 : ℕ := 604065057927775278387205676491238491619905244146830878356739812309914365494636735681563645485226276213185321286763301475351165803014034280331892495157034733468209949609208667699421923016455605866370923644320163693970767972354063772532379243627376933561268930931881339379551753833051733982036111522051095182238749352866813165242053499035706359102080514788285420438288032595430366809858051342371944102742712078660910083214831428598152317452414605029115514512342633481553168895709940406069240885588166401729750733852259413631740529381268585237734120517980623865549838512236016362585572679801987412488022552252100685361445247964613252754854284620508196284201883661193244417566465355283244909443465482586961369514289201893789964004859436929736475172116114321321675509251713619023910328200134582689826698453382661533302185358784202925092163176200717064715313995679916082137212080398167254874375714029816816881374810247123726569127502255498824531568468289959426581586130502179048241910677554910848655495468685200668976314288066981623020677138869937266522056009173966460235948425912961382299200338234128523865916726751953904523853180585757717572462874501542688158937098109887111000574544136925070135540308276996416938930118132244615588635621813912147574006161394565694644943979711455026211848237350847385551813517349936045266565529273920211570532320758343711566967757383624826547560544547436796991532970499833087273674317400382161697393300948061271107150872694781361881860266063925660060283495673992623020707704884625589853827526454938456596405604007085386727742194236216169798375977632203446042798392015015768545957333041965279026401264574212131314844627027383679345782564978237214749945337288117157839398486778738111516174189233500548986546086461198604597054470058216982680835537507407603909599888992568824728068872187477896316256311147630061155804287815686265270209301249088125451423798160631863013572765798937115255944455747271614371267622506040210061914329018317948407125720702332225377833612933719780513036955625763602181519654821366209949341711048387432318157348236752871904990200847411521916813370061420041555837041978476993651315048420714443437615919872137082318588695

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7207Check0 : maskChunkCheck 7207 mask7207 0 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7207Check512 : maskChunkCheck 7207 mask7207 512 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7207Check1024 : maskChunkCheck 7207 mask7207 1024 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7207Check1536 : maskChunkCheck 7207 mask7207 1536 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7207Check2048 : maskChunkCheck 7207 mask7207 2048 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7207Check2560 : maskChunkCheck 7207 mask7207 2560 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7207Check3072 : maskChunkCheck 7207 mask7207 3072 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7207Check3584 : maskChunkCheck 7207 mask7207 3584 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7207Check4096 : maskChunkCheck 7207 mask7207 4096 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7207Check4608 : maskChunkCheck 7207 mask7207 4608 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7207Check5120 : maskChunkCheck 7207 mask7207 5120 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7207Check5632 : maskChunkCheck 7207 mask7207 5632 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7207Check6144 : maskChunkCheck 7207 mask7207 6144 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7207Check6656 : maskChunkCheck 7207 mask7207 6656 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7207Check7168 : maskChunkCheck 7207 mask7207 7168 39 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7207Correct : maskCertificate 7207 mask7207 := by
  intro t
  have htop := t.isLt
  change mask7207.testBit (t.val*t.val % 7207) = true
  by_cases hb3584 : t.val < 3584
  ·
    by_cases hb1536 : t.val < 1536
    ·
      by_cases hb512 : t.val < 512
      ·
        exact maskChunk_correct mask7207Check0 (by omega) (by omega)
      ·
        by_cases hb1024 : t.val < 1024
        ·
          exact maskChunk_correct mask7207Check512 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7207Check1024 (by omega) (by omega)
    ·
      by_cases hb2560 : t.val < 2560
      ·
        by_cases hb2048 : t.val < 2048
        ·
          exact maskChunk_correct mask7207Check1536 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7207Check2048 (by omega) (by omega)
      ·
        by_cases hb3072 : t.val < 3072
        ·
          exact maskChunk_correct mask7207Check2560 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7207Check3072 (by omega) (by omega)
  ·
    by_cases hb5632 : t.val < 5632
    ·
      by_cases hb4608 : t.val < 4608
      ·
        by_cases hb4096 : t.val < 4096
        ·
          exact maskChunk_correct mask7207Check3584 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7207Check4096 (by omega) (by omega)
      ·
        by_cases hb5120 : t.val < 5120
        ·
          exact maskChunk_correct mask7207Check4608 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7207Check5120 (by omega) (by omega)
    ·
      by_cases hb6656 : t.val < 6656
      ·
        by_cases hb6144 : t.val < 6144
        ·
          exact maskChunk_correct mask7207Check5632 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7207Check6144 (by omega) (by omega)
      ·
        by_cases hb7168 : t.val < 7168
        ·
          exact maskChunk_correct mask7207Check6656 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7207Check7168 (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def mask7211 : ℕ := 14854667085956474985022567647879687745688174223343878811511549308426413717649784997733096291367717617061502053056332102810085404562815070327213240346313513631410312279465681990573642068264793067137379282606757103347054637637801731606242422322520679610884824605439423612081805012683639267478970765495257875723562894232284967382555632675015892605389623460127571641780914596798186695570007646360973296317279856013675049690005481566985603588979593332808827278938249757309241249040479066180874252969654240198843830926108393541587498068673084033542209836840752593838040403242023297949081753719304713601442752359965180050964570536041101429479846222242070293707277491681216339932228852134309266398836058566461045842970609561508628216213014286241370880269882116892926795387355132667843758337207086737631748584762606294053286074446071153336737428937937604644260050949273992651984038306280036679246581432517769016717595885817079759410075711590742384790646639175480564196653752457562059617224489990299006686234935133907932369618584172416724412596961413386284056148458060226561912965515727392972755941040025886942900791273509022796847151535607816866986055697525140928596398949694850059729137983877411994523290380430170671867147891660770654279854558792662523165471883116780728389621937355725190705964293322378796814528995568172427834885849564363979175061614669595318526391247390031177364458700493333110543545909708321114958619572969238686273468838637549233442126437953272444884526724409935178081174400913151364028945181957976649439393402269219106213603497378262444090123133896093973049749867102530257682913088967152786492807480612093187421444219909865159476735912080016874053977708090494626761835575957328962146625576812893835049705817287632335769778088559797744982351463821691577944199473386045448997015543470084293530641393570806070187936890888051830861874245000523794167388617649991592511364954627950222374997255109091804082454948237339999405283861130064044417150093396629413797275918244854498248331281173962047335826570731530533252630465795616267312821517778622761266934649211151979800962842945189551611545165576676348169949921460446468443439705919045064003879259272176295835466299

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7211Check0 : maskChunkCheck 7211 mask7211 0 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7211Check512 : maskChunkCheck 7211 mask7211 512 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7211Check1024 : maskChunkCheck 7211 mask7211 1024 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7211Check1536 : maskChunkCheck 7211 mask7211 1536 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7211Check2048 : maskChunkCheck 7211 mask7211 2048 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7211Check2560 : maskChunkCheck 7211 mask7211 2560 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7211Check3072 : maskChunkCheck 7211 mask7211 3072 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7211Check3584 : maskChunkCheck 7211 mask7211 3584 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7211Check4096 : maskChunkCheck 7211 mask7211 4096 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7211Check4608 : maskChunkCheck 7211 mask7211 4608 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7211Check5120 : maskChunkCheck 7211 mask7211 5120 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7211Check5632 : maskChunkCheck 7211 mask7211 5632 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7211Check6144 : maskChunkCheck 7211 mask7211 6144 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7211Check6656 : maskChunkCheck 7211 mask7211 6656 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7211Check7168 : maskChunkCheck 7211 mask7211 7168 43 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7211Correct : maskCertificate 7211 mask7211 := by
  intro t
  have htop := t.isLt
  change mask7211.testBit (t.val*t.val % 7211) = true
  by_cases hb3584 : t.val < 3584
  ·
    by_cases hb1536 : t.val < 1536
    ·
      by_cases hb512 : t.val < 512
      ·
        exact maskChunk_correct mask7211Check0 (by omega) (by omega)
      ·
        by_cases hb1024 : t.val < 1024
        ·
          exact maskChunk_correct mask7211Check512 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7211Check1024 (by omega) (by omega)
    ·
      by_cases hb2560 : t.val < 2560
      ·
        by_cases hb2048 : t.val < 2048
        ·
          exact maskChunk_correct mask7211Check1536 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7211Check2048 (by omega) (by omega)
      ·
        by_cases hb3072 : t.val < 3072
        ·
          exact maskChunk_correct mask7211Check2560 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7211Check3072 (by omega) (by omega)
  ·
    by_cases hb5632 : t.val < 5632
    ·
      by_cases hb4608 : t.val < 4608
      ·
        by_cases hb4096 : t.val < 4096
        ·
          exact maskChunk_correct mask7211Check3584 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7211Check4096 (by omega) (by omega)
      ·
        by_cases hb5120 : t.val < 5120
        ·
          exact maskChunk_correct mask7211Check4608 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7211Check5120 (by omega) (by omega)
    ·
      by_cases hb6656 : t.val < 6656
      ·
        by_cases hb6144 : t.val < 6144
        ·
          exact maskChunk_correct mask7211Check5632 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7211Check6144 (by omega) (by omega)
      ·
        by_cases hb7168 : t.val < 7168
        ·
          exact maskChunk_correct mask7211Check6656 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7211Check7168 (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def mask7213 : ℕ := 147461917869380786250681204441640670678518002237377736433404783337313507886339802269674233896202321770223674090681347102961422905689244710656727083802009354872510396275535265562147445741898630975746618906614419781569147865860908728091473058878784901116749431930522717435771065528533669682335628383417421122382441432610077024888210029251436707296302515500938440622443533054418357259946308194516779366376249485429647872507612224797580439421330815458527187230236543338137341730049288376618339846519807539897093958016951365787206528209311155686213839412586568916274592125624064421834356789203823245621035362013875714895554702941022658480197694586755585114307933641860780456158789340613768278269013938881829380844917787984657442248340613121057585304602256744077123454470433529021669650275170359833206031584762363338467521393219119460469670872552673236302475564923994095056271985551800647203318354083785289447311535712157845299940461835609117016328729475908508957309255127837226825724358723077052276700036282691678888530117975844581361327723032748908972148413370340832322208853909253964188443999654125883404712575966258574741607732608819578343336245565709999112097092474832837029542964523176813478902460164659903873444928978106239187890881415649425349490096318069493165298127708344720619202228169473218540827790264934763435578857511629680224901565206504185968087196704550966049765918685837567869902883728275081757627377174155798892071410389798125744849511564305288812548150972455045443943786624020891058992959480888126097828061434789765069330217453792304434644499885813864113617074071928716667400839887135063820318811683529658770023666944114020545805701816555061666003712846590253619297850940061657508976442216612072080274318124383659774621634965614032440781600153789793136599728752677151752612950833486117110844943323871108052827264693697087317648480998769856302871848171862944713222023569083994967199531629354967375920662777981468918095482386977723490020879422211740965243323497995706009247071784081441402029858562391323111377560949504656585238856382304255816862919564837463468610683818384381735262370250772855325331915112102336092397704648555775364360074488952242597255009819

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7213Check0 : maskChunkCheck 7213 mask7213 0 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7213Check512 : maskChunkCheck 7213 mask7213 512 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7213Check1024 : maskChunkCheck 7213 mask7213 1024 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7213Check1536 : maskChunkCheck 7213 mask7213 1536 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7213Check2048 : maskChunkCheck 7213 mask7213 2048 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7213Check2560 : maskChunkCheck 7213 mask7213 2560 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7213Check3072 : maskChunkCheck 7213 mask7213 3072 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7213Check3584 : maskChunkCheck 7213 mask7213 3584 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7213Check4096 : maskChunkCheck 7213 mask7213 4096 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7213Check4608 : maskChunkCheck 7213 mask7213 4608 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7213Check5120 : maskChunkCheck 7213 mask7213 5120 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7213Check5632 : maskChunkCheck 7213 mask7213 5632 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7213Check6144 : maskChunkCheck 7213 mask7213 6144 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7213Check6656 : maskChunkCheck 7213 mask7213 6656 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7213Check7168 : maskChunkCheck 7213 mask7213 7168 45 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7213Correct : maskCertificate 7213 mask7213 := by
  intro t
  have htop := t.isLt
  change mask7213.testBit (t.val*t.val % 7213) = true
  by_cases hb3584 : t.val < 3584
  ·
    by_cases hb1536 : t.val < 1536
    ·
      by_cases hb512 : t.val < 512
      ·
        exact maskChunk_correct mask7213Check0 (by omega) (by omega)
      ·
        by_cases hb1024 : t.val < 1024
        ·
          exact maskChunk_correct mask7213Check512 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7213Check1024 (by omega) (by omega)
    ·
      by_cases hb2560 : t.val < 2560
      ·
        by_cases hb2048 : t.val < 2048
        ·
          exact maskChunk_correct mask7213Check1536 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7213Check2048 (by omega) (by omega)
      ·
        by_cases hb3072 : t.val < 3072
        ·
          exact maskChunk_correct mask7213Check2560 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7213Check3072 (by omega) (by omega)
  ·
    by_cases hb5632 : t.val < 5632
    ·
      by_cases hb4608 : t.val < 4608
      ·
        by_cases hb4096 : t.val < 4096
        ·
          exact maskChunk_correct mask7213Check3584 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7213Check4096 (by omega) (by omega)
      ·
        by_cases hb5120 : t.val < 5120
        ·
          exact maskChunk_correct mask7213Check4608 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7213Check5120 (by omega) (by omega)
    ·
      by_cases hb6656 : t.val < 6656
      ·
        by_cases hb6144 : t.val < 6144
        ·
          exact maskChunk_correct mask7213Check5632 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7213Check6144 (by omega) (by omega)
      ·
        by_cases hb7168 : t.val < 7168
        ·
          exact maskChunk_correct mask7213Check6656 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7213Check7168 (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def mask7219 : ℕ := 5307571771275350899431915314697989282213109768330880152569805629444694891276493834134741482331818327004636413137329241209728683338119572169103533490111449914323782217438692498847383702540141647796124007817473107986985681781881846120851219321033622703529342983755859808407055423063903675658398762024125945971128000203592477826181556389586644325769664577263123449053383415270925486201255781224660032002752640100553257982158530408677941597212160055524715309252181048824762440977231376499520145420840151003517566501395857640520914918612773282102292009124127333558628705739533074855436375811118552249560067931354142440672441826066166741574629530987165403144275374946043996233850914232132844595648665541630692341336499069971559925665962289117454833601041880516575618913131113626056145855981683561102487159625372625107012352463071676425507127940215032223318503360694523145648725116940001419479687163556655307408006776434143145142844351494806067250080069054245343611228407912539688901480513432756910982599467138783979046960749418109429602593951014700990594067990128866745335930879394024545771868865052836123863694047819846303728290738504489039175090895247106987629359114171710280415736761232039303553296220848058136474752190804005349182189903839284799773148730677613361067941270965311346149205547636261501399837494283441185622245768382919973887621843245174035597401932926869873943859481770024149404342997794426584061936057402620665654586564843653596280501634435298953802896045907982423765477587946733919704028609730473919269427026152030626682395494817742890485163653250703630363819521684539461894945274987609710075030411502076856213317990425607001796437237541894316528736859112401043662023646312987701118527625979827689642904640016879614092784239244218585721839123191978352376719599616138914963796220494129501237166481195618390586069683774306136925877536737728599749654923698114148281683508405786488855771872584444727666690810741141659290002215076010878481374397986512520240043398579661900343894305019915688242988181885704635907411445121373146004499468540875406009890934640505732179800309766913099941830078284218587429984789607567822741900559961548370331629360285892731764314038899

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7219Check0 : maskChunkCheck 7219 mask7219 0 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7219Check512 : maskChunkCheck 7219 mask7219 512 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7219Check1024 : maskChunkCheck 7219 mask7219 1024 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7219Check1536 : maskChunkCheck 7219 mask7219 1536 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7219Check2048 : maskChunkCheck 7219 mask7219 2048 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7219Check2560 : maskChunkCheck 7219 mask7219 2560 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7219Check3072 : maskChunkCheck 7219 mask7219 3072 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7219Check3584 : maskChunkCheck 7219 mask7219 3584 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7219Check4096 : maskChunkCheck 7219 mask7219 4096 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7219Check4608 : maskChunkCheck 7219 mask7219 4608 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7219Check5120 : maskChunkCheck 7219 mask7219 5120 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7219Check5632 : maskChunkCheck 7219 mask7219 5632 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7219Check6144 : maskChunkCheck 7219 mask7219 6144 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7219Check6656 : maskChunkCheck 7219 mask7219 6656 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7219Check7168 : maskChunkCheck 7219 mask7219 7168 51 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7219Correct : maskCertificate 7219 mask7219 := by
  intro t
  have htop := t.isLt
  change mask7219.testBit (t.val*t.val % 7219) = true
  by_cases hb3584 : t.val < 3584
  ·
    by_cases hb1536 : t.val < 1536
    ·
      by_cases hb512 : t.val < 512
      ·
        exact maskChunk_correct mask7219Check0 (by omega) (by omega)
      ·
        by_cases hb1024 : t.val < 1024
        ·
          exact maskChunk_correct mask7219Check512 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7219Check1024 (by omega) (by omega)
    ·
      by_cases hb2560 : t.val < 2560
      ·
        by_cases hb2048 : t.val < 2048
        ·
          exact maskChunk_correct mask7219Check1536 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7219Check2048 (by omega) (by omega)
      ·
        by_cases hb3072 : t.val < 3072
        ·
          exact maskChunk_correct mask7219Check2560 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7219Check3072 (by omega) (by omega)
  ·
    by_cases hb5632 : t.val < 5632
    ·
      by_cases hb4608 : t.val < 4608
      ·
        by_cases hb4096 : t.val < 4096
        ·
          exact maskChunk_correct mask7219Check3584 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7219Check4096 (by omega) (by omega)
      ·
        by_cases hb5120 : t.val < 5120
        ·
          exact maskChunk_correct mask7219Check4608 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7219Check5120 (by omega) (by omega)
    ·
      by_cases hb6656 : t.val < 6656
      ·
        by_cases hb6144 : t.val < 6144
        ·
          exact maskChunk_correct mask7219Check5632 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7219Check6144 (by omega) (by omega)
      ·
        by_cases hb7168 : t.val < 7168
        ·
          exact maskChunk_correct mask7219Check6656 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7219Check7168 (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def mask7229 : ℕ := 8555826145083001810473907045016613223211330660063968585798368547175367040629471817713090650656482988022344340885384199801647207426123695296090853202523699994025630075782386366085296453489497254304404935043953449040746172235996720930607648062869403542585955177253527469997341834327126722378894798260341095551060448959061723233586487819212323278360754102511983488825955736644719527462570945600296295983460589495747462618080622175592503287410313623814424890429558913559484266883497357804464917547658345391396670840944093690690288836488270083725680866926959308397262658459267809290431671679283845976096848247190043084925283949577798215800941604949058716485304990478881603394053378368190465714760630488951535049092069528424590886522678359365294294703289836364185190886421876488225559628712535862001571840143544838553349484394988408691959901963299742663876474305048654836715110084197277752351237882514543117824844436554098044178250520301065814737025853758449229195234938844870296528187280977856695492539191948878456047826041831294757742584048000838117212732270422897092999019195447913255695966735487140981664774921138884366158933393614890915584650790858234180170432611654698455037037300336676601300552099513038587248546813572317412670793318118655300576477157973461886108469370331463814761335076644237985697148684337927145417483448853248205799546256826161739228125073805763746723196304876865864465163122318058785828198312616502441188616291393949842581118533390425178342437121240734202334379346864904676314720279525640128372874953183400060757293385317056682943254900619714362331180490272850527617561715152020579123324245803603182487117575567565247535202382999673374799150551273289271827443863323999491741360980501981451401022770467615647376898762402639585618174957679181762731136833322922601372164708877072638262586013640124414093258748268971951978443777009682001466410867412566375934235859491346047103193699442856002223747253640593506853834951617253552715916027499987886789258501928195220037014310778516594551253894875370658338229485284807998745892682184011481415782757700658058048539531031907724159087444510746405408430108459341215341772117795690184017835237519048421802585689383539

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7229Check0 : maskChunkCheck 7229 mask7229 0 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7229Check512 : maskChunkCheck 7229 mask7229 512 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7229Check1024 : maskChunkCheck 7229 mask7229 1024 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7229Check1536 : maskChunkCheck 7229 mask7229 1536 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7229Check2048 : maskChunkCheck 7229 mask7229 2048 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7229Check2560 : maskChunkCheck 7229 mask7229 2560 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7229Check3072 : maskChunkCheck 7229 mask7229 3072 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7229Check3584 : maskChunkCheck 7229 mask7229 3584 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7229Check4096 : maskChunkCheck 7229 mask7229 4096 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7229Check4608 : maskChunkCheck 7229 mask7229 4608 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7229Check5120 : maskChunkCheck 7229 mask7229 5120 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7229Check5632 : maskChunkCheck 7229 mask7229 5632 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7229Check6144 : maskChunkCheck 7229 mask7229 6144 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7229Check6656 : maskChunkCheck 7229 mask7229 6656 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7229Check7168 : maskChunkCheck 7229 mask7229 7168 61 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7229Correct : maskCertificate 7229 mask7229 := by
  intro t
  have htop := t.isLt
  change mask7229.testBit (t.val*t.val % 7229) = true
  by_cases hb3584 : t.val < 3584
  ·
    by_cases hb1536 : t.val < 1536
    ·
      by_cases hb512 : t.val < 512
      ·
        exact maskChunk_correct mask7229Check0 (by omega) (by omega)
      ·
        by_cases hb1024 : t.val < 1024
        ·
          exact maskChunk_correct mask7229Check512 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7229Check1024 (by omega) (by omega)
    ·
      by_cases hb2560 : t.val < 2560
      ·
        by_cases hb2048 : t.val < 2048
        ·
          exact maskChunk_correct mask7229Check1536 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7229Check2048 (by omega) (by omega)
      ·
        by_cases hb3072 : t.val < 3072
        ·
          exact maskChunk_correct mask7229Check2560 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7229Check3072 (by omega) (by omega)
  ·
    by_cases hb5632 : t.val < 5632
    ·
      by_cases hb4608 : t.val < 4608
      ·
        by_cases hb4096 : t.val < 4096
        ·
          exact maskChunk_correct mask7229Check3584 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7229Check4096 (by omega) (by omega)
      ·
        by_cases hb5120 : t.val < 5120
        ·
          exact maskChunk_correct mask7229Check4608 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7229Check5120 (by omega) (by omega)
    ·
      by_cases hb6656 : t.val < 6656
      ·
        by_cases hb6144 : t.val < 6144
        ·
          exact maskChunk_correct mask7229Check5632 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7229Check6144 (by omega) (by omega)
      ·
        by_cases hb7168 : t.val < 7168
        ·
          exact maskChunk_correct mask7229Check6656 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7229Check7168 (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def mask7237 : ℕ := 2474444442797785923605146322075859650155138474179019212709775675955920101880670825396030651419737155126104373370218370477554421850496768377526022830889763416748290452241106352587728276511408507835160463019010826417603699695274521965343339570708744011254862932184471954342330365441212393436742044422157904916209723852342389531728535754990441792539930044353729742568339869868464722779087103031529289878688235090670487164147987570390443166167393895933812313826003928127550585946718989597904257577718849128401882121125938790971153817425834058726373029892368475288491220784344566036461288373634813409375473191517160672943703735270163414676082568860971452027483923616317429276448128674221110604963236296385335146057615660277365828075795765242731195841071815284766044242831115904300991890077512406768890844984276924428712560787862456819056344574143231108345112481269094413001136675628052066943238262497274318707047119193652422773136092807467757240888635916466191161316664735638166385129663518201085759149219129881053850981906811230563874820846955046118664453199058733091847256993707841707796767858000769542911384536987327497392111360264775999981143203345635405973707790732713870861361021091331135438317160226078373167416012648237711791639942029196714631416522673665687506549105276091719700099515657223091315722751329073325500252875602882956815246741084668956472800976576038811616584329152572230353763646957608276361683057345785431017194934509361896001850784867376585949480779275246979970261037506112124613836561431795308373279133356046472339867869321389513981198198272685385237062869789593749086632598678705465281505273962381909172122308629281064084763548966956432530797992961803217014312312120085467543515497429133864690731223352232958421667162962083399486600299121442183068246817297038742047096265369456317594377804992856622398931836281433848233905492018212675306305130704271295572571903898961006262640450481950850102148894921251476567190769731512190746778351810349953555144227280907808541036506401686970269080385919335056551644160354986094089048625642496473391719688826528310604732426648185954066517420645564140635242243394105250520181787093991879975581726618528836529310709838345755

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7237Check0 : maskChunkCheck 7237 mask7237 0 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7237Check512 : maskChunkCheck 7237 mask7237 512 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7237Check1024 : maskChunkCheck 7237 mask7237 1024 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7237Check1536 : maskChunkCheck 7237 mask7237 1536 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7237Check2048 : maskChunkCheck 7237 mask7237 2048 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7237Check2560 : maskChunkCheck 7237 mask7237 2560 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7237Check3072 : maskChunkCheck 7237 mask7237 3072 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7237Check3584 : maskChunkCheck 7237 mask7237 3584 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7237Check4096 : maskChunkCheck 7237 mask7237 4096 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7237Check4608 : maskChunkCheck 7237 mask7237 4608 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7237Check5120 : maskChunkCheck 7237 mask7237 5120 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7237Check5632 : maskChunkCheck 7237 mask7237 5632 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7237Check6144 : maskChunkCheck 7237 mask7237 6144 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7237Check6656 : maskChunkCheck 7237 mask7237 6656 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7237Check7168 : maskChunkCheck 7237 mask7237 7168 69 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7237Correct : maskCertificate 7237 mask7237 := by
  intro t
  have htop := t.isLt
  change mask7237.testBit (t.val*t.val % 7237) = true
  by_cases hb3584 : t.val < 3584
  ·
    by_cases hb1536 : t.val < 1536
    ·
      by_cases hb512 : t.val < 512
      ·
        exact maskChunk_correct mask7237Check0 (by omega) (by omega)
      ·
        by_cases hb1024 : t.val < 1024
        ·
          exact maskChunk_correct mask7237Check512 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7237Check1024 (by omega) (by omega)
    ·
      by_cases hb2560 : t.val < 2560
      ·
        by_cases hb2048 : t.val < 2048
        ·
          exact maskChunk_correct mask7237Check1536 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7237Check2048 (by omega) (by omega)
      ·
        by_cases hb3072 : t.val < 3072
        ·
          exact maskChunk_correct mask7237Check2560 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7237Check3072 (by omega) (by omega)
  ·
    by_cases hb5632 : t.val < 5632
    ·
      by_cases hb4608 : t.val < 4608
      ·
        by_cases hb4096 : t.val < 4096
        ·
          exact maskChunk_correct mask7237Check3584 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7237Check4096 (by omega) (by omega)
      ·
        by_cases hb5120 : t.val < 5120
        ·
          exact maskChunk_correct mask7237Check4608 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7237Check5120 (by omega) (by omega)
    ·
      by_cases hb6656 : t.val < 6656
      ·
        by_cases hb6144 : t.val < 6144
        ·
          exact maskChunk_correct mask7237Check5632 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7237Check6144 (by omega) (by omega)
      ·
        by_cases hb7168 : t.val < 7168
        ·
          exact maskChunk_correct mask7237Check6656 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7237Check7168 (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def mask7243 : ℕ := 94228834887909321901110369110549883219076476820748258503402188477672920683087277082587455501107968574539600120056602848079831856815535070794430361072889367790365873611958365996822482770703057504561862972097572360103588873400619856896936659385998470987450033278400545536535542728431902106284162680028019616403407584151384607849502801965461948028979607173258945749752249096414932834229070807959540398964427424086294038144140913325408710215485149452327493777133466608729026640563869646062235753206784351440628524502528574952959921616577971738799761814863144698861308057001684867595916314807465943030416347674000196505676433213455640184234564345578735339372112973613305432246379819215402590015927885782731285297184995956572638518119019462867217295590118457338152833463822298746212637032355777754315404840629896375332902050793424577223486328796020622248778824118045707769577428056847498062570077287920562992279928868562774603573210437646604552077153813200180488187726924094472165638297631642978452241617645291116052309050722840031532134187929792181096251263128590490441101993366549550231705646247876719704841009888026041988054874037815609154986608864784850274328355405416304790062465407313510474661934576784476393582224512509819015068351427823147877340784557056355466789702918491121990049506759134770740353255395114691196730200920168654781191614295410104808272659748055447930983160281407679157841385539642148039317835192254410323916942117159002983747410189994804919999445558167736270897270060537531241233022763234732400833267297239406450174272698757507496164448865290465806703163992903700147811825480355917593606985203019031770133510386761220607003257086756079646844472531948872346031355845794345414118923056832398419864029625254465400890548818905743538442613433905635075449176567931972661855192615838863402146999704959540406125875350875644879497459177596206100000883294505798808359856654334152340114627468276928545559902086453098124022012414657854746385174810835372253700505040901314011525952414152867414357070620381268691860963188267612207621100969037579980982984595975295845586529741411364025726948953936361149446303797362992016215321649378113350352583066051137913960437371772307155

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7243Check0 : maskChunkCheck 7243 mask7243 0 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7243Check512 : maskChunkCheck 7243 mask7243 512 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7243Check1024 : maskChunkCheck 7243 mask7243 1024 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7243Check1536 : maskChunkCheck 7243 mask7243 1536 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7243Check2048 : maskChunkCheck 7243 mask7243 2048 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7243Check2560 : maskChunkCheck 7243 mask7243 2560 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7243Check3072 : maskChunkCheck 7243 mask7243 3072 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7243Check3584 : maskChunkCheck 7243 mask7243 3584 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7243Check4096 : maskChunkCheck 7243 mask7243 4096 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7243Check4608 : maskChunkCheck 7243 mask7243 4608 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7243Check5120 : maskChunkCheck 7243 mask7243 5120 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7243Check5632 : maskChunkCheck 7243 mask7243 5632 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7243Check6144 : maskChunkCheck 7243 mask7243 6144 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7243Check6656 : maskChunkCheck 7243 mask7243 6656 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7243Check7168 : maskChunkCheck 7243 mask7243 7168 75 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7243Correct : maskCertificate 7243 mask7243 := by
  intro t
  have htop := t.isLt
  change mask7243.testBit (t.val*t.val % 7243) = true
  by_cases hb3584 : t.val < 3584
  ·
    by_cases hb1536 : t.val < 1536
    ·
      by_cases hb512 : t.val < 512
      ·
        exact maskChunk_correct mask7243Check0 (by omega) (by omega)
      ·
        by_cases hb1024 : t.val < 1024
        ·
          exact maskChunk_correct mask7243Check512 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7243Check1024 (by omega) (by omega)
    ·
      by_cases hb2560 : t.val < 2560
      ·
        by_cases hb2048 : t.val < 2048
        ·
          exact maskChunk_correct mask7243Check1536 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7243Check2048 (by omega) (by omega)
      ·
        by_cases hb3072 : t.val < 3072
        ·
          exact maskChunk_correct mask7243Check2560 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7243Check3072 (by omega) (by omega)
  ·
    by_cases hb5632 : t.val < 5632
    ·
      by_cases hb4608 : t.val < 4608
      ·
        by_cases hb4096 : t.val < 4096
        ·
          exact maskChunk_correct mask7243Check3584 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7243Check4096 (by omega) (by omega)
      ·
        by_cases hb5120 : t.val < 5120
        ·
          exact maskChunk_correct mask7243Check4608 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7243Check5120 (by omega) (by omega)
    ·
      by_cases hb6656 : t.val < 6656
      ·
        by_cases hb6144 : t.val < 6144
        ·
          exact maskChunk_correct mask7243Check5632 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7243Check6144 (by omega) (by omega)
      ·
        by_cases hb7168 : t.val < 7168
        ·
          exact maskChunk_correct mask7243Check6656 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7243Check7168 (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def mask7247 : ℕ := 149455023165115725430115202647246863035685212696060050333420648402211628244286868015823824539353546016609420513335479178315352275725974995255688464195361737581487592659760935963227872113231268914368796214246060905529442485573867077961018974212598318828984372116474718749528585071246736843152540959492869303308987224525389369245310661020995210532177510175488612212596131708426522245089824325723915810227027675629432963868344811520188884811866998206588434840379469104956510386692823269733923035365423810715985371076120372523163780641865249044242469278990266613756265317932760207344789086420954822156516132566204862204163379864236038218247685751930651360560972211561889189231565872911082100446715998005311192163959982154023723457952747939910500433576864598343705134906219533194984053366725496384273921201710284838063853821833964952420712005699408605739802823763028061573898085802350567209898526753362313164914273229393245455681144887153387472954693073363262296742296696138619616717350019215626377839751017125921036733644278851171722381561219259982127429713640587037369415427108983221613513081359989533222511033961876114889709406149160436256621661569955022741312181787917316548193234961972828968554366404426868684100592393231195160057069314063083597202374189684701710705318765922810102495072973137443319694887630856962803047003530493696240872012696575715482071752998383225435914035257073483228466951714083714838791200039496779067825821286410812692903587022783738158180013223567257192895240820011460733076939534971776896425987460181992491692100071812552661447104820860464713984269442529062743534478387878284217088728654513857320727112303881987785769664658174992836803771764982299187917230789668515533890724288467085533129406142659609057220250292006882059654567654387439430451235898781401723187637629387228305997908262633012996795568311323027059568273551202564021516486898263262445129007512401080503967405064883903695402585732847028332792949107953681690745810830448962628649832983904198688668273278878411817576335778822049263715456539176487523704097635058876997604060115039201134675212902637767872105034187031823911214361936693502477822248334480271135035924007608622486850016707546518367

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7247Check0 : maskChunkCheck 7247 mask7247 0 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7247Check512 : maskChunkCheck 7247 mask7247 512 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7247Check1024 : maskChunkCheck 7247 mask7247 1024 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7247Check1536 : maskChunkCheck 7247 mask7247 1536 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7247Check2048 : maskChunkCheck 7247 mask7247 2048 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7247Check2560 : maskChunkCheck 7247 mask7247 2560 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7247Check3072 : maskChunkCheck 7247 mask7247 3072 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7247Check3584 : maskChunkCheck 7247 mask7247 3584 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7247Check4096 : maskChunkCheck 7247 mask7247 4096 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7247Check4608 : maskChunkCheck 7247 mask7247 4608 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7247Check5120 : maskChunkCheck 7247 mask7247 5120 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7247Check5632 : maskChunkCheck 7247 mask7247 5632 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7247Check6144 : maskChunkCheck 7247 mask7247 6144 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7247Check6656 : maskChunkCheck 7247 mask7247 6656 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7247Check7168 : maskChunkCheck 7247 mask7247 7168 79 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7247Correct : maskCertificate 7247 mask7247 := by
  intro t
  have htop := t.isLt
  change mask7247.testBit (t.val*t.val % 7247) = true
  by_cases hb3584 : t.val < 3584
  ·
    by_cases hb1536 : t.val < 1536
    ·
      by_cases hb512 : t.val < 512
      ·
        exact maskChunk_correct mask7247Check0 (by omega) (by omega)
      ·
        by_cases hb1024 : t.val < 1024
        ·
          exact maskChunk_correct mask7247Check512 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7247Check1024 (by omega) (by omega)
    ·
      by_cases hb2560 : t.val < 2560
      ·
        by_cases hb2048 : t.val < 2048
        ·
          exact maskChunk_correct mask7247Check1536 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7247Check2048 (by omega) (by omega)
      ·
        by_cases hb3072 : t.val < 3072
        ·
          exact maskChunk_correct mask7247Check2560 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7247Check3072 (by omega) (by omega)
  ·
    by_cases hb5632 : t.val < 5632
    ·
      by_cases hb4608 : t.val < 4608
      ·
        by_cases hb4096 : t.val < 4096
        ·
          exact maskChunk_correct mask7247Check3584 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7247Check4096 (by omega) (by omega)
      ·
        by_cases hb5120 : t.val < 5120
        ·
          exact maskChunk_correct mask7247Check4608 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7247Check5120 (by omega) (by omega)
    ·
      by_cases hb6656 : t.val < 6656
      ·
        by_cases hb6144 : t.val < 6144
        ·
          exact maskChunk_correct mask7247Check5632 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7247Check6144 (by omega) (by omega)
      ·
        by_cases hb7168 : t.val < 7168
        ·
          exact maskChunk_correct mask7247Check6656 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7247Check7168 (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def mask7253 : ℕ := 138375656173876985945117738954495498155214206910262664861884525513755247418892195069260483135836522022153035898112056214400392609204359784379284371037832204876141784937649915455994067583660303115771695820951876982645799787962800314150833027195000667389676176536675029599655130220812185256554539507217571348248827507976547909404093847067190467834188424147080116617534213712423264466906374821580291447434541312986016476323748363277263365299186525469982498711285836379874664870532237138134240774887746745821610513859594376423789950342103698549405065238708835629338494816131263283469386408657676762522826905603781816943463775733004721057760016313087175952379617028688881955828950935802360887261142022604647348409630858643887876418971468253299815898000746045647993456608484569304812080832656121516770554545403898225210638235980426693710378610334108831686321060128330304311379903947165143784656048906958950318579751300354156178639462622475481569699356709595275062097551280007421720964124450082131006776153455776497781721388023893964711917824325660307383326413269005463136319670602191511376918890806604831302300397167196115648348301777505363741613751094964010772841758028556876524966319290816223405779534827581854344920024124146860337219593857995554288600915762867646739810086504931545015766585622927117389877378530798958327584024015245061412553018725963620518058696458407313000808156140419947844929218277024764902321389997883374920145716222966112472018388262578597840576936666036251010332478788740179957960175987888064044044137926692850860070764689695315391127823387992615343787999157891916265930612247782170826969327853397286476566783923307247945585562727024462756080007371906282150184762924464575118880378617544207409458192168266352414644703107295902303914345208116551170725979229281276206487981535709330676797111940862204448761092647234185622244286145384142930321438149452134646407430817184246644069849766746381940253768308181600807793312743135370283308968618999501984331187160094446332405387796704181853641807531325965663830362038848627586462627226428164561079475280007049000883755264606867308605912779456846184566470079535284846795972680849918507604924498837081716656028301779385036499

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7253Check0 : maskChunkCheck 7253 mask7253 0 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7253Check512 : maskChunkCheck 7253 mask7253 512 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7253Check1024 : maskChunkCheck 7253 mask7253 1024 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7253Check1536 : maskChunkCheck 7253 mask7253 1536 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7253Check2048 : maskChunkCheck 7253 mask7253 2048 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7253Check2560 : maskChunkCheck 7253 mask7253 2560 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7253Check3072 : maskChunkCheck 7253 mask7253 3072 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7253Check3584 : maskChunkCheck 7253 mask7253 3584 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7253Check4096 : maskChunkCheck 7253 mask7253 4096 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7253Check4608 : maskChunkCheck 7253 mask7253 4608 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7253Check5120 : maskChunkCheck 7253 mask7253 5120 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7253Check5632 : maskChunkCheck 7253 mask7253 5632 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7253Check6144 : maskChunkCheck 7253 mask7253 6144 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7253Check6656 : maskChunkCheck 7253 mask7253 6656 512 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7253Check7168 : maskChunkCheck 7253 mask7253 7168 85 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask7253Correct : maskCertificate 7253 mask7253 := by
  intro t
  have htop := t.isLt
  change mask7253.testBit (t.val*t.val % 7253) = true
  by_cases hb3584 : t.val < 3584
  ·
    by_cases hb1536 : t.val < 1536
    ·
      by_cases hb512 : t.val < 512
      ·
        exact maskChunk_correct mask7253Check0 (by omega) (by omega)
      ·
        by_cases hb1024 : t.val < 1024
        ·
          exact maskChunk_correct mask7253Check512 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7253Check1024 (by omega) (by omega)
    ·
      by_cases hb2560 : t.val < 2560
      ·
        by_cases hb2048 : t.val < 2048
        ·
          exact maskChunk_correct mask7253Check1536 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7253Check2048 (by omega) (by omega)
      ·
        by_cases hb3072 : t.val < 3072
        ·
          exact maskChunk_correct mask7253Check2560 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7253Check3072 (by omega) (by omega)
  ·
    by_cases hb5632 : t.val < 5632
    ·
      by_cases hb4608 : t.val < 4608
      ·
        by_cases hb4096 : t.val < 4096
        ·
          exact maskChunk_correct mask7253Check3584 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7253Check4096 (by omega) (by omega)
      ·
        by_cases hb5120 : t.val < 5120
        ·
          exact maskChunk_correct mask7253Check4608 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7253Check5120 (by omega) (by omega)
    ·
      by_cases hb6656 : t.val < 6656
      ·
        by_cases hb6144 : t.val < 6144
        ·
          exact maskChunk_correct mask7253Check5632 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7253Check6144 (by omega) (by omega)
      ·
        by_cases hb7168 : t.val < 7168
        ·
          exact maskChunk_correct mask7253Check6656 (by omega) (by omega)
        ·
          exact maskChunk_correct mask7253Check7168 (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def squareMasks : List (ℕ × ℕ) := [(7001,mask7001), (7013,mask7013), (7019,mask7019), (7027,mask7027), (7039,mask7039), (7043,mask7043), (7057,mask7057), (7069,mask7069), (7079,mask7079), (7103,mask7103), (7109,mask7109), (7121,mask7121), (7127,mask7127), (7129,mask7129), (7151,mask7151), (7159,mask7159), (7177,mask7177), (7187,mask7187), (7193,mask7193), (7207,mask7207), (7211,mask7211), (7213,mask7213), (7219,mask7219), (7229,mask7229), (7237,mask7237), (7243,mask7243), (7247,mask7247), (7253,mask7253)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma squareMasks_correct {e : ℕ × ℕ} (h : e ∈ squareMasks) :
    0 < e.1 ∧ maskCertificate e.1 e.2 := by
  simp only [squareMasks,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide,mask7001Correct⟩
  · exact ⟨by decide,mask7013Correct⟩
  · exact ⟨by decide,mask7019Correct⟩
  · exact ⟨by decide,mask7027Correct⟩
  · exact ⟨by decide,mask7039Correct⟩
  · exact ⟨by decide,mask7043Correct⟩
  · exact ⟨by decide,mask7057Correct⟩
  · exact ⟨by decide,mask7069Correct⟩
  · exact ⟨by decide,mask7079Correct⟩
  · exact ⟨by decide,mask7103Correct⟩
  · exact ⟨by decide,mask7109Correct⟩
  · exact ⟨by decide,mask7121Correct⟩
  · exact ⟨by decide,mask7127Correct⟩
  · exact ⟨by decide,mask7129Correct⟩
  · exact ⟨by decide,mask7151Correct⟩
  · exact ⟨by decide,mask7159Correct⟩
  · exact ⟨by decide,mask7177Correct⟩
  · exact ⟨by decide,mask7187Correct⟩
  · exact ⟨by decide,mask7193Correct⟩
  · exact ⟨by decide,mask7207Correct⟩
  · exact ⟨by decide,mask7211Correct⟩
  · exact ⟨by decide,mask7213Correct⟩
  · exact ⟨by decide,mask7219Correct⟩
  · exact ⟨by decide,mask7229Correct⟩
  · exact ⟨by decide,mask7237Correct⟩
  · exact ⟨by decide,mask7243Correct⟩
  · exact ⟨by decide,mask7247Correct⟩
  · exact ⟨by decide,mask7253Correct⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def squareModulus : ℕ := 792954869659418066639719096780484629697514661327748541876720043319975747174832146419326493201787922861015103

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma squareMasks_dvd {e : ℕ × ℕ} (h : e ∈ squareMasks) : e.1 ∣ squareModulus := by
  simp only [squareMasks,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
end FactorialSeparation
