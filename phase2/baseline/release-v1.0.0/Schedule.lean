import Composition
import CodeTables.Part1
import CodeTables.Part2
import CodeTables.Part3
import CodeTables.Part4
import CodeTables.Part5
import CodeTables.Part6
import CodeTables.Part7
import CodeTables.Part8
import CodeTables.Part9

namespace OddCycle.Certificate

open CheckedTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def bv : Block 11 sep 3 weights := ⟨base, base_weights⟩

private def en1 : Fin 2 → ℕ := (Fin.cases 3 (fun _ => 3))
private def Wn1 : Fin 2 → A → ℕ := (Fin.cases weights (fun _ => weights))
private def chn1 : (i : Fin 2) → Block 11 sep (en1 i) (Wn1 i) :=
  (Fin.cases bv (fun _ => bv))
private def wtn1 : Array ℕ := #[0, 16129, 9, 2376, 0, 2367, 0, 162, 0, 20173, 0, 0, 0, 0, 0, 879, 0, 0, 0, 0, 0, 0, 0, 852, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 861, 0, 0, 0, 0, 0, 0, 0, 870, 0, 0]
private def wn1 (a : A) : ℕ := wtn1[a.val]?.getD 0
private theorem countn1 : ∀ a, rowWeight (lookupRow t1 a) Wn1 = wn1 a := by decide
private def bn1 : Block 11 sep 6 wn1 :=
  Block.join en1 Wn1 chn1 t1 ok_t1 wn1 countn1

private def en2 : Fin 3 → ℕ := (Fin.cases 3 (Fin.cases 3 (fun _ => 3)))
private def Wn2 : Fin 3 → A → ℕ := (Fin.cases weights (Fin.cases weights (fun _ => weights)))
private def chn2 : (i : Fin 3) → Block 11 sep (en2 i) (Wn2 i) :=
  (Fin.cases bv (Fin.cases bv (fun _ => bv)))
private def wtn2 : Array ℕ := #[0, 2051020, 3645, 468702, 0, 467073, 0, 66096, 0, 2867365, 0, 0, 0, 0, 0, 193005, 0, 0, 0, 0, 0, 0, 0, 181476, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 185310, 0, 0, 0, 0, 0, 0, 0, 189144, 0, 0]
private def wn2 (a : A) : ℕ := wtn2[a.val]?.getD 0
private theorem countn2 : ∀ a, rowWeight (lookupRow t2 a) Wn2 = wn2 a := by decide
private def bn2 : Block 11 sep 9 wn2 :=
  Block.join en2 Wn2 chn2 t2 ok_t2 wn2 countn2

private def en3 : Fin 3 → ℕ := (Fin.cases 6 (Fin.cases 9 (fun _ => 6)))
private def Wn3 : Fin 3 → A → ℕ := (Fin.cases wn1 (Fin.cases wn2 (fun _ => wn1)))
private def chn3 : (i : Fin 3) → Block 11 sep (en3 i) (Wn3 i) :=
  (Fin.cases bn1 (Fin.cases bn2 (fun _ => bn1)))
private def wtn3 : Array ℕ := #[0, 0, 10348241425191, 873910628711659, 0, 0, 0, 487846922426946, 0, 1176747600597757, 0, 123883688790, 0, 0, 0, 206512641465897, 0, 0, 0, 0, 0, 0, 0, 172416720778284, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 119173372740, 183584818124553, 0, 0, 0, 0, 0, 0, 0, 194991257087544, 0, 0]
private def wn3 (a : A) : ℕ := wtn3[a.val]?.getD 0
private theorem countn3 : ∀ a, rowWeight (lookupRow t3 a) Wn3 = wn3 a := by decide
private def bn3 : Block 11 sep 21 wn3 :=
  Block.join en3 Wn3 chn3 t3 ok_t3 wn3 countn3

private def en4 : Fin 3 → ℕ := (Fin.cases 3 (Fin.cases 3 (fun _ => 3)))
private def Wn4 : Fin 3 → A → ℕ := (Fin.cases weights (Fin.cases weights (fun _ => weights)))
private def chn4 : (i : Fin 3) → Block 11 sep (en4 i) (Wn4 i) :=
  (Fin.cases bv (Fin.cases bv (fun _ => bv)))
private def wtn4 : Array ℕ := #[0, 2051020, 3645, 468702, 0, 467073, 0, 66096, 0, 2867365, 0, 0, 0, 0, 0, 193005, 0, 0, 0, 0, 0, 0, 0, 181476, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 185310, 0, 0, 0, 0, 0, 0, 0, 189144, 0, 0]
private def wn4 (a : A) : ℕ := wtn4[a.val]?.getD 0
private theorem countn4 : ∀ a, rowWeight (lookupRow t4 a) Wn4 = wn4 a := by decide
private def bn4 : Block 11 sep 9 wn4 :=
  Block.join en4 Wn4 chn4 t4 ok_t4 wn4 countn4

private def en5 : Fin 3 → ℕ := (Fin.cases 3 (Fin.cases 3 (fun _ => 9)))
private def Wn5 : Fin 3 → A → ℕ := (Fin.cases weights (Fin.cases weights (fun _ => wn4)))
private def chn5 : (i : Fin 3) → Block 11 sep (en5 i) (Wn5 i) :=
  (Fin.cases bv (Fin.cases bv (fun _ => bn4)))
private def wtn5 : Array ℕ := #[0, 33192561655, 244660887, 13630103199, 0, 13493746548, 0, 4088508615, 0, 58019734453, 0, 1552770, 0, 0, 0, 6890891397, 0, 0, 0, 0, 0, 0, 0, 6102277044, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1552770, 6363368241, 0, 0, 0, 0, 0, 0, 0, 6627553476, 0, 0]
private def wn5 (a : A) : ℕ := wtn5[a.val]?.getD 0
private theorem countn5 : ∀ a, rowWeight (lookupRow t5 a) Wn5 = wn5 a := by decide
private def bn5 : Block 11 sep 15 wn5 :=
  Block.join en5 Wn5 chn5 t5 ok_t5 wn5 countn5

private def en6 : Fin 3 → ℕ := (Fin.cases 15 (Fin.cases 6 (fun _ => 9)))
private def Wn6 : Fin 3 → A → ℕ := (Fin.cases wn5 (Fin.cases wn1 (fun _ => wn2)))
private def chn6 : (i : Fin 3) → Block 11 sep (en6 i) (Wn6 i) :=
  (Fin.cases bn5 (Fin.cases bn1 (fun _ => bn2)))
private def wtn6 : Array ℕ := #[0, 0, 62543165304176719785, 2252876316634287098722, 0, 0, 0, 1952508607989181007058, 0, 3415456343474828453815, 0, 1432058283936597150, 0, 0, 0, 922231237847622180204, 0, 0, 0, 0, 0, 0, 0, 707123428502479877964, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1264429052521558470, 777047086988238384588, 0, 0, 0, 0, 0, 0, 0, 849621819766550349963, 0, 0]
private def wn6 (a : A) : ℕ := wtn6[a.val]?.getD 0
private theorem countn6 : ∀ a, rowWeight (lookupRow t6 a) Wn6 = wn6 a := by decide
private def bn6 : Block 11 sep 30 wn6 :=
  Block.join en6 Wn6 chn6 t6 ok_t6 wn6 countn6

private def en7 : Fin 3 → ℕ := (Fin.cases 3 (Fin.cases 3 (fun _ => 6)))
private def Wn7 : Fin 3 → A → ℕ := (Fin.cases weights (Fin.cases weights (fun _ => wn1)))
private def chn7 : (i : Fin 3) → Block 11 sep (en7 i) (Wn7 i) :=
  (Fin.cases bv (Fin.cases bv (fun _ => bn1)))
private def wtn7 : Array ℕ := #[0, 260724547, 0, 81957375, 1040148, 82601244, 0, 18013995, 0, 407761396, 0, 0, 0, 0, 0, 34367124, 0, 0, 0, 3834, 0, 0, 0, 37672437, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36568002, 0, 0, 0, 0, 0, 0, 3834, 35463729, 0, 0]
private def wn7 (a : A) : ℕ := wtn7[a.val]?.getD 0
private theorem countn7 : ∀ a, rowWeight (lookupRow t7 a) Wn7 = wn7 a := by decide
private def bn7 : Block 11 sep 12 wn7 :=
  Block.join en7 Wn7 chn7 t7 ok_t7 wn7 countn7

private def en8 : Fin 3 → ℕ := (Fin.cases 3 (Fin.cases 3 (fun _ => 3)))
private def Wn8 : Fin 3 → A → ℕ := (Fin.cases weights (Fin.cases weights (fun _ => weights)))
private def chn8 : (i : Fin 3) → Block 11 sep (en8 i) (Wn8 i) :=
  (Fin.cases bv (Fin.cases bv (fun _ => bv)))
private def wtn8 : Array ℕ := #[0, 2051020, 0, 467073, 3645, 468702, 0, 66096, 0, 2867365, 0, 0, 0, 0, 0, 181476, 0, 0, 0, 0, 0, 0, 0, 193005, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 189144, 0, 0, 0, 0, 0, 0, 0, 185310, 0, 0]
private def wn8 (a : A) : ℕ := wtn8[a.val]?.getD 0
private theorem countn8 : ∀ a, rowWeight (lookupRow t8 a) Wn8 = wn8 a := by decide
private def bn8 : Block 11 sep 9 wn8 :=
  Block.join en8 Wn8 chn8 t8 ok_t8 wn8 countn8

private def en9 : Fin 3 → ℕ := (Fin.cases 12 (Fin.cases 9 (fun _ => 6)))
private def Wn9 : Fin 3 → A → ℕ := (Fin.cases wn7 (Fin.cases wn8 (fun _ => wn1)))
private def chn9 : (i : Fin 3) → Block 11 sep (en9 i) (Wn9 i) :=
  (Fin.cases bn7 (Fin.cases bn8 (fun _ => bn1)))
private def wtn9 : Array ℕ := #[0, 0, 353548069904268180, 16404219939555775063, 0, 0, 0, 12457701585417676824, 0, 23927454948961993150, 0, 6680378906696250, 0, 0, 0, 5678201351680571943, 0, 0, 0, 0, 0, 0, 0, 4476848720881226868, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6092050342264677, 4867857414335065752, 0, 0, 0, 0, 0, 0, 0, 5271374572577799399, 0, 0]
private def wn9 (a : A) : ℕ := wtn9[a.val]?.getD 0
private theorem countn9 : ∀ a, rowWeight (lookupRow t9 a) Wn9 = wn9 a := by decide
private def bn9 : Block 11 sep 27 wn9 :=
  Block.join en9 Wn9 chn9 t9 ok_t9 wn9 countn9

private def en10 : Fin 3 → ℕ := (Fin.cases 21 (Fin.cases 30 (fun _ => 27)))
private def Wn10 : Fin 3 → A → ℕ := (Fin.cases wn3 (Fin.cases wn6 (fun _ => wn9)))
private def chn10 : (i : Fin 3) → Block 11 sep (en10 i) (Wn10 i) :=
  (Fin.cases bn3 (Fin.cases bn6 (fun _ => bn9)))
private def wtn10 : Array ℕ := #[0, 9563990900886951426811126482866203090104370604018424843, 15149641248637040818398779235228225090690264790530, 59716190414400560586860869194568093483994151961661614906, 0, 0, 0, 132987155364737123719474368329197707172098750802380193026, 0, 113369573825134993353643727276931421652024032923810444787, 0, 1084897903071942761182316818398349020014506906933629234, 0, 0, 0, 103816669417930285013784771447486296880659296483531971186, 0, 0, 0, 0, 0, 0, 0, 51993653571247996512604587225493206165844272593296090140, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 856348432038600878188126383592862400661813439600520525, 67505455599214176101068868866788886877985351500005661385, 0, 0, 0, 0, 0, 0, 20139789727613210321101394900866218097811201025010200, 84667958265381387027997412629210614288394749079649338374, 0, 0]
private def wn10 (a : A) : ℕ := wtn10[a.val]?.getD 0
private theorem countn10 : ∀ a, rowWeight (lookupRow t10 a) Wn10 = wn10 a := by decide
private def bn10 : Block 11 sep 78 wn10 :=
  Block.join en10 Wn10 chn10 t10 ok_t10 wn10 countn10

private def en11 : Fin 3 → ℕ := (Fin.cases 3 (Fin.cases 3 (fun _ => 3)))
private def Wn11 : Fin 3 → A → ℕ := (Fin.cases weights (Fin.cases weights (fun _ => weights)))
private def chn11 : (i : Fin 3) → Block 11 sep (en11 i) (Wn11 i) :=
  (Fin.cases bv (Fin.cases bv (fun _ => bv)))
private def wtn11 : Array ℕ := #[0, 2051020, 3645, 468702, 0, 467073, 0, 66096, 0, 2867365, 0, 0, 0, 0, 0, 193005, 0, 0, 0, 0, 0, 0, 0, 181476, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 185310, 0, 0, 0, 0, 0, 0, 0, 189144, 0, 0]
private def wn11 (a : A) : ℕ := wtn11[a.val]?.getD 0
private theorem countn11 : ∀ a, rowWeight (lookupRow t11 a) Wn11 = wn11 a := by decide
private def bn11 : Block 11 sep 9 wn11 :=
  Block.join en11 Wn11 chn11 t11 ok_t11 wn11 countn11

private def en12 : Fin 3 → ℕ := (Fin.cases 3 (Fin.cases 9 (fun _ => 3)))
private def Wn12 : Fin 3 → A → ℕ := (Fin.cases weights (Fin.cases wn11 (fun _ => weights)))
private def chn12 : (i : Fin 3) → Block 11 sep (en12 i) (Wn12 i) :=
  (Fin.cases bv (Fin.cases bn11 (fun _ => bv)))
private def wtn12 : Array ℕ := #[0, 33190824610, 244660887, 13631840244, 0, 13493746548, 0, 4088508615, 0, 58019734453, 0, 1552770, 0, 0, 0, 6890891397, 0, 0, 0, 0, 0, 0, 0, 6102277044, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1552770, 6363368241, 0, 0, 0, 0, 0, 0, 0, 6627553476, 0, 0]
private def wn12 (a : A) : ℕ := wtn12[a.val]?.getD 0
private theorem countn12 : ∀ a, rowWeight (lookupRow t12 a) Wn12 = wn12 a := by decide
private def bn12 : Block 11 sep 15 wn12 :=
  Block.join en12 Wn12 chn12 t12 ok_t12 wn12 countn12

private def en13 : Fin 3 → ℕ := (Fin.cases 3 (Fin.cases 3 (fun _ => 15)))
private def Wn13 : Fin 3 → A → ℕ := (Fin.cases weights (Fin.cases weights (fun _ => wn12)))
private def chn13 : (i : Fin 3) → Block 11 sep (en13 i) (Wn13 i) :=
  (Fin.cases bv (Fin.cases bv (fun _ => bn12)))
private def wtn13 : Array ℕ := #[0, 538814688117805, 0, 328143018003678, 10416679396011, 334591723627731, 0, 159938416214163, 0, 1176609562843039, 0, 0, 0, 0, 0, 172479128069172, 0, 0, 0, 136197072162, 0, 0, 0, 206508353083005, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1322960040, 195184379671482, 0, 0, 0, 0, 0, 0, 136197072162, 183696832496487, 0, 0]
private def wn13 (a : A) : ℕ := wtn13[a.val]?.getD 0
private theorem countn13 : ∀ a, rowWeight (lookupRow t13 a) Wn13 = wn13 a := by decide
private def bn13 : Block 11 sep 21 wn13 :=
  Block.join en13 Wn13 chn13 t13 ok_t13 wn13 countn13

private def en14 : Fin 3 → ℕ := (Fin.cases 3 (Fin.cases 3 (fun _ => 21)))
private def Wn14 : Fin 3 → A → ℕ := (Fin.cases weights (Fin.cases weights (fun _ => wn13)))
private def chn14 : (i : Fin 3) → Block 11 sep (en14 i) (Wn14 i) :=
  (Fin.cases bv (Fin.cases bv (fun _ => bn13)))
private def wtn14 : Array ℕ := #[0, 8786830159270337626, 0, 7344707627770872723, 362943104331211182, 7583519611877345199, 0, 5126049341963694846, 0, 23917595507872972489, 0, 0, 0, 0, 0, 4480340485929053436, 0, 0, 0, 7242378626133666, 0, 0, 563580977040, 5680010912339448765, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 142716071728584, 5282200778304566214, 0, 0, 0, 0, 0, 0, 7241803138516266, 4874136763319787897, 0, 0]
private def wn14 (a : A) : ℕ := wtn14[a.val]?.getD 0
private theorem countn14 : ∀ a, rowWeight (lookupRow t14 a) Wn14 = wn14 a := by decide
private def bn14 : Block 11 sep 27 wn14 :=
  Block.join en14 Wn14 chn14 t14 ok_t14 wn14 countn14

private def en15 : Fin 2 → ℕ := (Fin.cases 27 (fun _ => 3))
private def Wn15 : Fin 2 → A → ℕ := (Fin.cases wn14 (fun _ => weights))
private def chn15 : (i : Fin 2) → Block 11 sep (en15 i) (Wn15 i) :=
  (Fin.cases bn14 (fun _ => bv))
private def wtn15 : Array ℕ := #[0, 1115949157363211279500, 62801283646831881060, 1130746661015494163751, 0, 1077961708810271728962, 0, 877631199741569713968, 0, 3413360323681601771851, 0, 2117247077904614118, 0, 0, 508176713925432, 922372493567549334762, 0, 0, 0, 0, 0, 0, 0, 707961135525544505379, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1050061455084858570, 778502617204988162532, 0, 0, 0, 0, 0, 0, 41991091601007726, 852294737815955567940, 0, 0]
private def wn15 (a : A) : ℕ := wtn15[a.val]?.getD 0
private theorem countn15 : ∀ a, rowWeight (lookupRow t15 a) Wn15 = wn15 a := by decide
private def bn15 : Block 11 sep 30 wn15 :=
  Block.join en15 Wn15 chn15 t15 ok_t15 wn15 countn15

private def en16 : Fin 3 → ℕ := (Fin.cases 3 (Fin.cases 3 (fun _ => 3)))
private def Wn16 : Fin 3 → A → ℕ := (Fin.cases weights (Fin.cases weights (fun _ => weights)))
private def chn16 : (i : Fin 3) → Block 11 sep (en16 i) (Wn16 i) :=
  (Fin.cases bv (Fin.cases bv (fun _ => bv)))
private def wtn16 : Array ℕ := #[0, 2051020, 3645, 468702, 0, 467073, 0, 66096, 0, 2867365, 0, 0, 0, 0, 0, 193005, 0, 0, 0, 0, 0, 0, 0, 181476, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 185310, 0, 0, 0, 0, 0, 0, 0, 189144, 0, 0]
private def wn16 (a : A) : ℕ := wtn16[a.val]?.getD 0
private theorem countn16 : ∀ a, rowWeight (lookupRow t16 a) Wn16 = wn16 a := by decide
private def bn16 : Block 11 sep 9 wn16 :=
  Block.join en16 Wn16 chn16 t16 ok_t16 wn16 countn16

private def en17 : Fin 3 → ℕ := (Fin.cases 9 (Fin.cases 3 (fun _ => 3)))
private def Wn17 : Fin 3 → A → ℕ := (Fin.cases wn16 (Fin.cases weights (fun _ => weights)))
private def chn17 : (i : Fin 3) → Block 11 sep (en17 i) (Wn17 i) :=
  (Fin.cases bn16 (Fin.cases bv (fun _ => bv)))
private def wtn17 : Array ℕ := #[0, 33190824610, 244660887, 13631840244, 0, 13493746548, 0, 4088508615, 0, 58019734453, 0, 1552770, 0, 0, 0, 6890891397, 0, 0, 0, 0, 0, 0, 0, 6102277044, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1552770, 6363368241, 0, 0, 0, 0, 0, 0, 0, 6627553476, 0, 0]
private def wn17 (a : A) : ℕ := wtn17[a.val]?.getD 0
private theorem countn17 : ∀ a, rowWeight (lookupRow t17 a) Wn17 = wn17 a := by decide
private def bn17 : Block 11 sep 15 wn17 :=
  Block.join en17 Wn17 chn17 t17 ok_t17 wn17 countn17

private def en18 : Fin 2 → ℕ := (Fin.cases 15 (fun _ => 3))
private def Wn18 : Fin 2 → A → ℕ := (Fin.cases wn17 (fun _ => weights))
private def chn18 : (i : Fin 2) → Block 11 sep (en18 i) (Wn18 i) :=
  (Fin.cases bn17 (fun _ => bv))
private def wtn18 : Array ℕ := #[0, 4215239383780, 51580711764, 2175522316848, 0, 2133866952018, 0, 836964030303, 0, 8259479624827, 0, 954476001, 0, 0, 0, 1209910829985, 0, 0, 0, 0, 0, 0, 0, 1040582543607, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 225151650, 1096747598304, 0, 0, 0, 0, 0, 0, 4658310, 1154144562102, 0, 0]
private def wn18 (a : A) : ℕ := wtn18[a.val]?.getD 0
private theorem countn18 : ∀ a, rowWeight (lookupRow t18 a) Wn18 = wn18 a := by decide
private def bn18 : Block 11 sep 18 wn18 :=
  Block.join en18 Wn18 chn18 t18 ok_t18 wn18 countn18

private def en19 : Fin 2 → ℕ := (Fin.cases 18 (fun _ => 3))
private def Wn19 : Fin 2 → A → ℕ := (Fin.cases wn18 (fun _ => weights))
private def chn19 : (i : Fin 2) → Block 11 sep (en19 i) (Wn19 i) :=
  (Fin.cases bn18 (fun _ => bv))
private def wtn19 : Array ℕ := #[0, 535338265168063, 10136724430725, 337902148441179, 0, 328143059928468, 0, 160144287813729, 0, 1176478702643392, 0, 290277727434, 0, 0, 13974930, 206476297223844, 0, 0, 0, 0, 0, 0, 0, 172541160066675, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32646989250, 183806840628561, 0, 0, 0, 0, 0, 0, 1336934970, 195419657149113, 0, 0]
private def wn19 (a : A) : ℕ := wtn19[a.val]?.getD 0
private theorem countn19 : ∀ a, rowWeight (lookupRow t19 a) Wn19 = wn19 a := by decide
private def bn19 : Block 11 sep 21 wn19 :=
  Block.join en19 Wn19 chn19 t19 ok_t19 wn19 countn19

private def en20 : Fin 3 → ℕ := (Fin.cases 6 (Fin.cases 15 (fun _ => 3)))
private def Wn20 : Fin 3 → A → ℕ := (Fin.cases wn1 (Fin.cases wn17 (fun _ => weights)))
private def chn20 : (i : Fin 3) → Block 11 sep (en20 i) (Wn20 i) :=
  (Fin.cases bn1 (Fin.cases bn17 (fun _ => bv)))
private def wtn20 : Array ℕ := #[0, 0, 1943375287891752, 119562792420619252, 0, 0, 0, 78592833522684090, 0, 167721649486571659, 0, 36832149447048, 0, 0, 0, 34513287335050704, 0, 0, 0, 0, 0, 0, 0, 28011131205245763, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27578858185971, 30147481538823156, 0, 0, 0, 0, 0, 0, 0, 32349134241561273, 0, 0]
private def wn20 (a : A) : ℕ := wtn20[a.val]?.getD 0
private theorem countn20 : ∀ a, rowWeight (lookupRow t20 a) Wn20 = wn20 a := by decide
private def bn20 : Block 11 sep 24 wn20 :=
  Block.join en20 Wn20 chn20 t20 ok_t20 wn20 countn20

private def en21 : Fin 2 → ℕ := (Fin.cases 24 (fun _ => 3))
private def Wn21 : Fin 2 → A → ℕ := (Fin.cases wn20 (fun _ => weights))
private def chn21 : (i : Fin 2) → Block 11 sep (en21 i) (Wn21 i) :=
  (Fin.cases bn20 (fun _ => bv))
private def wtn21 : Array ℕ := #[0, 110496448341144, 348332432769015561, 16381570008800396152, 0, 0, 0, 12472025992574766318, 0, 23920124585546668834, 0, 11060291085156072, 0, 0, 0, 5676434475747531102, 0, 0, 0, 0, 0, 0, 0, 4480745579604613323, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3998934436965795, 4874549771589072597, 0, 0, 0, 0, 0, 0, 82736574557913, 5284231858102569030, 0, 0]
private def wn21 (a : A) : ℕ := wtn21[a.val]?.getD 0
private theorem countn21 : ∀ a, rowWeight (lookupRow t21 a) Wn21 = wn21 a := by decide
private def bn21 : Block 11 sep 27 wn21 :=
  Block.join en21 Wn21 chn21 t21 ok_t21 wn21 countn21

private def en22 : Fin 2 → ℕ := (Fin.cases 27 (fun _ => 3))
private def Wn22 : Fin 2 → A → ℕ := (Fin.cases wn21 (fun _ => weights))
private def chn22 : (i : Fin 2) → Block 11 sep (en22 i) (Wn22 i) :=
  (Fin.cases bn21 (fun _ => bv))
private def wtn22 : Array ℕ := #[0, 47213922194793504, 60815447595399956265, 2248058810987052680323, 0, 994468035070296, 0, 1955877899002544681478, 0, 3413720175448125035950, 0, 2615558632399208907, 0, 0, 248209723673739, 921909747362741474385, 0, 0, 0, 0, 0, 0, 0, 708026246060495098368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 579845493360040275, 778570090637055533067, 0, 0, 0, 0, 0, 0, 23745396898121031, 852597890706003407382, 0, 0]
private def wn22 (a : A) : ℕ := wtn22[a.val]?.getD 0
private theorem countn22 : ∀ a, rowWeight (lookupRow t22 a) Wn22 = wn22 a := by decide
private def bn22 : Block 11 sep 30 wn22 :=
  Block.join en22 Wn22 chn22 t22 ok_t22 wn22 countn22

private def en23 : Fin 2 → ℕ := (Fin.cases 30 (fun _ => 3))
private def Wn23 : Fin 2 → A → ℕ := (Fin.cases wn22 (fun _ => weights))
private def chn23 : (i : Fin 2) → Block 11 sep (en23 i) (Wn23 i) :=
  (Fin.cases bn22 (fun _ => bv))
private def wtn23 : Array ℕ := #[0, 13842844015936401729, 10394979611155879347144, 309049492234614912716221, 0, 560172952522701792, 0, 303834833604464768569881, 0, 487521841576248348175993, 0, 553855668586887533589, 0, 0, 106481971456034031, 148205011290948266556723, 0, 0, 0, 0, 0, 0, 0, 110780887466934679076106, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 84077596537205839875, 123133823668717427402565, 0, 0, 0, 0, 0, 0, 5111382839613307227, 136203636186816730140534, 0, 0]
private def wn23 (a : A) : ℕ := wtn23[a.val]?.getD 0
private theorem countn23 : ∀ a, rowWeight (lookupRow t23 a) Wn23 = wn23 a := by decide
private def bn23 : Block 11 sep 33 wn23 :=
  Block.join en23 Wn23 chn23 t23 ok_t23 wn23 countn23

private def en24 : Fin 2 → ℕ := (Fin.cases 33 (fun _ => 3))
private def Wn24 : Fin 2 → A → ℕ := (Fin.cases wn23 (fun _ => weights))
private def chn24 : (i : Fin 2) → Block 11 sep (en24 i) (Wn24 i) :=
  (Fin.cases bn23 (fun _ => bv))
private def wtn24 : Array ℕ := #[0, 3419608195784585620350, 1746059889518003628439902, 42569025699322933638918175, 0, 200769117686515059273, 0, 46837501344315498361394862, 0, 69674378424151785271364035, 0, 109832443772805667811070, 0, 0, 30454588465596754083, 23624761360844052499873455, 0, 0, 0, 0, 0, 0, 0, 17193451545033469473335031, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12191251497894846781875, 19316969956692772017899904, 0, 0, 0, 0, 0, 0, 978049152836707145859, 21581509576971842037034785, 0, 0]
private def wn24 (a : A) : ℕ := wtn24[a.val]?.getD 0
private theorem countn24 : ∀ a, rowWeight (lookupRow t23 a) Wn24 = wn24 a := by decide
private def bn24 : Block 11 sep 36 wn24 :=
  Block.join en24 Wn24 chn24 t23 ok_t23 wn24 countn24

private def en25 : Fin 3 → ℕ := (Fin.cases 3 (Fin.cases 3 (fun _ => 6)))
private def Wn25 : Fin 3 → A → ℕ := (Fin.cases weights (Fin.cases weights (fun _ => wn1)))
private def chn25 : (i : Fin 3) → Block 11 sep (en25 i) (Wn25 i) :=
  (Fin.cases bv (Fin.cases bv (fun _ => bn1)))
private def wtn25 : Array ℕ := #[0, 260716636, 1040148, 82609155, 0, 81957375, 0, 18013995, 0, 407761396, 0, 3834, 0, 0, 0, 37672437, 0, 0, 0, 0, 0, 0, 0, 34367124, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3834, 35463729, 0, 0, 0, 0, 0, 0, 0, 36568002, 0, 0]
private def wn25 (a : A) : ℕ := wtn25[a.val]?.getD 0
private theorem countn25 : ∀ a, rowWeight (lookupRow t25 a) Wn25 = wn25 a := by decide
private def bn25 : Block 11 sep 12 wn25 :=
  Block.join en25 Wn25 chn25 t25 ok_t25 wn25 countn25

private def en26 : Fin 3 → ℕ := (Fin.cases 12 (Fin.cases 9 (fun _ => 9)))
private def Wn26 : Fin 3 → A → ℕ := (Fin.cases wn25 (Fin.cases wn11 (fun _ => wn4)))
private def chn26 : (i : Fin 3) → Block 11 sep (en26 i) (Wn26 i) :=
  (Fin.cases bn25 (Fin.cases bn11 (fun _ => bn4)))
private def wtn26 : Array ℕ := #[0, 0, 62982090036086778855, 2253895531262161872562, 0, 0, 0, 1951818045923665864197, 0, 3415744172780326130974, 0, 1316304440471473560, 0, 0, 0, 922463818039765819524, 0, 0, 0, 0, 0, 0, 0, 706922755496914360980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1232361291883757985, 776670644435978991045, 0, 0, 0, 0, 0, 0, 0, 848880412293644017554, 0, 0]
private def wn26 (a : A) : ℕ := wtn26[a.val]?.getD 0
private theorem countn26 : ∀ a, rowWeight (lookupRow t26 a) Wn26 = wn26 a := by decide
private def bn26 : Block 11 sep 30 wn26 :=
  Block.join en26 Wn26 chn26 t26 ok_t26 wn26 countn26

private def en27 : Fin 2 → ℕ := (Fin.cases 3 (fun _ => 3))
private def Wn27 : Fin 2 → A → ℕ := (Fin.cases weights (fun _ => weights))
private def chn27 : (i : Fin 2) → Block 11 sep (en27 i) (Wn27 i) :=
  (Fin.cases bv (fun _ => bv))
private def wtn27 : Array ℕ := #[0, 16129, 0, 2367, 9, 2376, 0, 162, 0, 20173, 0, 0, 0, 0, 0, 852, 0, 0, 0, 0, 0, 0, 0, 879, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 870, 0, 0, 0, 0, 0, 0, 0, 861, 0, 0]
private def wn27 (a : A) : ℕ := wtn27[a.val]?.getD 0
private theorem countn27 : ∀ a, rowWeight (lookupRow t27 a) Wn27 = wn27 a := by decide
private def bn27 : Block 11 sep 6 wn27 :=
  Block.join en27 Wn27 chn27 t27 ok_t27 wn27 countn27

private def en28 : Fin 3 → ℕ := (Fin.cases 3 (Fin.cases 3 (fun _ => 6)))
private def Wn28 : Fin 3 → A → ℕ := (Fin.cases weights (Fin.cases weights (fun _ => wn27)))
private def chn28 : (i : Fin 3) → Block 11 sep (en28 i) (Wn28 i) :=
  (Fin.cases bv (Fin.cases bv (fun _ => bn27)))
private def wtn28 : Array ℕ := #[0, 260716636, 1040148, 82609155, 0, 81957375, 0, 18013995, 0, 407761396, 0, 3834, 0, 0, 0, 37672437, 0, 0, 0, 0, 0, 0, 0, 34367124, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3834, 35463729, 0, 0, 0, 0, 0, 0, 0, 36568002, 0, 0]
private def wn28 (a : A) : ℕ := wtn28[a.val]?.getD 0
private theorem countn28 : ∀ a, rowWeight (lookupRow t28 a) Wn28 = wn28 a := by decide
private def bn28 : Block 11 sep 12 wn28 :=
  Block.join en28 Wn28 chn28 t28 ok_t28 wn28 countn28

private def en29 : Fin 3 → ℕ := (Fin.cases 3 (Fin.cases 12 (fun _ => 3)))
private def Wn29 : Fin 3 → A → ℕ := (Fin.cases weights (Fin.cases wn28 (fun _ => weights)))
private def chn29 : (i : Fin 3) → Block 11 sep (en29 i) (Wn29 i) :=
  (Fin.cases bv (Fin.cases bn28 (fun _ => bv)))
private def wtn29 : Array ℕ := #[0, 4225225119175, 52373671740, 2166083976807, 0, 2132999885412, 0, 837169094277, 0, 8259862493710, 0, 522045108, 0, 0, 0, 1210001820174, 0, 0, 0, 0, 0, 0, 0, 1040391397728, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 522045108, 1096418977956, 0, 0, 0, 0, 0, 0, 3266568, 1153483977240, 0, 0]
private def wn29 (a : A) : ℕ := wtn29[a.val]?.getD 0
private theorem countn29 : ∀ a, rowWeight (lookupRow t29 a) Wn29 = wn29 a := by decide
private def bn29 : Block 11 sep 18 wn29 :=
  Block.join en29 Wn29 chn29 t29 ok_t29 wn29 countn29

private def en30 : Fin 3 → ℕ := (Fin.cases 36 (Fin.cases 30 (fun _ => 18)))
private def Wn30 : Fin 3 → A → ℕ := (Fin.cases wn24 (Fin.cases wn26 (fun _ => wn29)))
private def chn30 : (i : Fin 3) → Block 11 sep (en30 i) (Wn30 i) :=
  (Fin.cases bn24 (Fin.cases bn26 (fun _ => bn29)))
private def wtn30 : Array ℕ := #[0, 19592904175174410279374525761845674909955072540, 270662910157109426775058136820036420323039155989050448886809, 1226695168245840315968330144444850297275840408289346939589863, 0, 0, 0, 2906958416539844966851984435815828774336289534196064077597640, 48027336610306421606243859615904438931410322304720, 2373622063480123388161091128081399916762144422635651027603280, 17941762966940139401085860893522595531326413325248, 30013372302216885702205317923682052609382865826609181905293, 0, 0, 4046721567255953415246048170865492537123731523376803360, 2389134396929788046989725918305296623255420248267739842743938, 0, 0, 0, 0, 0, 0, 0, 1139525967843083435037831345363069771172823065214423470888260, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20943539447465293175820305360394115291278482460216197447610, 1512554938152483583220396055704038386818910881634865194982956, 0, 0, 0, 240506940568497498132337828725172664847780773486986200, 0, 0, 0, 1930374593609373105841894133867411380510201253184055413931260, 0, 0]
private def wn30 (a : A) : ℕ := wtn30[a.val]?.getD 0
private theorem countn30 : ∀ a, rowWeight (lookupRow t30 a) Wn30 = wn30 a := by decide
private def bn30 : Block 11 sep 84 wn30 :=
  Block.join en30 Wn30 chn30 t30 ok_t30 wn30 countn30

private def en31 : Fin 4 → ℕ := (Fin.cases 78 (Fin.cases 30 (Fin.cases 21 (fun _ => 84))))
private def Wn31 : Fin 4 → A → ℕ := (Fin.cases wn10 (Fin.cases wn15 (Fin.cases wn19 (fun _ => wn30))))
private def chn31 : (i : Fin 4) → Block 11 sep (en31 i) (Wn31 i) :=
  (Fin.cases bn10 (Fin.cases bn15 (Fin.cases bn19 (fun _ => bn30))))
def M : ℕ := 15582599747725938556497387007339123693403494682504054348610751383542277727755627434157080590458611172608390494998068584563458916101473230372692587835786446
private theorem countFinal : rowWeight t31 Wn31 = M := by decide
theorem independence : M ≤ alpha 11 213 :=
  Block.finish en31 Wn31 chn31 t31 ok_t31 M countFinal

end OddCycle.Certificate
