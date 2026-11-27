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
import CodeTables.Part10
import CodeTables.Part11
import CodeTables.Part12
import CodeTables.Part13
import CodeTables.Part14
import CodeTables.Part15
import CodeTables.Part16
import CodeTables.Part17
import CodeTables.Part18
import CodeTables.Part19
import CodeTables.Part20
import CodeTables.Part21
import CodeTables.Part22
import CodeTables.Part23
import CodeTables.Part24
import CodeTables.Part25
import CodeTables.Part26
import CodeTables.Part27
import CodeTables.Part28
import CodeTables.Part29
import CodeTables.Part30
import CodeTables.Part31

namespace OddCycle.Certificate

open CheckedTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def bv0 : Block 11 sep 3 weights := ⟨base, base_weights⟩

private def e0 : Fin 2 → ℕ := (Fin.cases 3 (fun _ => 3))
private def W0 : Fin 2 → A → ℕ := (Fin.cases weights (fun _ => weights))
private def ch0 : (j : Fin 2) → Block 11 sep (e0 j) (W0 j) :=
  (Fin.cases bv0 (fun _ => bv0))
private def wt0 : Array ℕ := #[0, 16129, 9, 2376, 0, 2367, 0, 162, 0, 20173, 0, 0, 0, 0, 0, 879, 0, 0, 0, 0, 0, 0, 0, 852, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 861, 0, 0, 0, 0, 0, 0, 0, 870, 0, 0, 0, 0, 0, 0]
private def w0 (a : A) : ℕ := wt0[a.val]?.getD 0
private theorem count0 : ∀ a, rowWeight (lookupRow t0 a) W0 = w0 a := by decide
private def b0 : Block 11 sep 6 w0 :=
  Block.join e0 W0 ch0 t0 ok_t0 w0 count0

private def e1 : Fin 3 → ℕ := (Fin.cases 3 (Fin.cases 3 (fun _ => 3)))
private def W1 : Fin 3 → A → ℕ := (Fin.cases weights (Fin.cases weights (fun _ => weights)))
private def ch1 : (j : Fin 3) → Block 11 sep (e1 j) (W1 j) :=
  (Fin.cases bv0 (Fin.cases bv0 (fun _ => bv0)))
private def wt1 : Array ℕ := #[0, 2051074, 3645, 468648, 0, 467073, 0, 66096, 0, 2867365, 0, 0, 0, 0, 0, 193005, 0, 0, 0, 0, 0, 0, 0, 181476, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 185310, 0, 0, 0, 0, 0, 0, 0, 189144, 0, 0, 0, 0, 0, 0]
private def w1 (a : A) : ℕ := wt1[a.val]?.getD 0
private theorem count1 : ∀ a, rowWeight (lookupRow t1 a) W1 = w1 a := by decide
private def b1 : Block 11 sep 9 w1 :=
  Block.join e1 W1 ch1 t1 ok_t1 w1 count1

private def e2 : Fin 3 → ℕ := (Fin.cases 6 (Fin.cases 9 (fun _ => 6)))
private def W2 : Fin 3 → A → ℕ := (Fin.cases w0 (Fin.cases w1 (fun _ => w0)))
private def ch2 : (j : Fin 3) → Block 11 sep (e2 j) (W2 j) :=
  (Fin.cases b0 (Fin.cases b1 (fun _ => b0)))
private def wt2 : Array ℕ := #[0, 0, 10348284883554, 873910585253296, 0, 0, 0, 487846922426946, 0, 1176813142306981, 0, 58386908565, 0, 0, 0, 206528195956647, 0, 0, 0, 0, 0, 0, 0, 172416720778284, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 107939363508, 183584818124553, 0, 0, 0, 0, 0, 0, 0, 194991257087544, 0, 0, 0, 0, 0, 0]
private def w2 (a : A) : ℕ := wt2[a.val]?.getD 0
private theorem count2 : ∀ a, rowWeight (lookupRow t2 a) W2 = w2 a := by decide
private def b2 : Block 11 sep 21 w2 :=
  Block.join e2 W2 ch2 t2 ok_t2 w2 count2

private def e3 : Fin 3 → ℕ := (Fin.cases 3 (Fin.cases 3 (fun _ => 3)))
private def W3 : Fin 3 → A → ℕ := (Fin.cases weights (Fin.cases weights (fun _ => weights)))
private def ch3 : (j : Fin 3) → Block 11 sep (e3 j) (W3 j) :=
  (Fin.cases bv0 (Fin.cases bv0 (fun _ => bv0)))
private def wt3 : Array ℕ := #[0, 2051074, 3645, 468648, 0, 467073, 0, 66096, 0, 2867365, 0, 0, 0, 0, 0, 193005, 0, 0, 0, 0, 0, 0, 0, 181476, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 185310, 0, 0, 0, 0, 0, 0, 0, 189144, 0, 0, 0, 0, 0, 0]
private def w3 (a : A) : ℕ := wt3[a.val]?.getD 0
private theorem count3 : ∀ a, rowWeight (lookupRow t3 a) W3 = w3 a := by decide
private def b3 : Block 11 sep 9 w3 :=
  Block.join e3 W3 ch3 t3 ok_t3 w3 count3

private def e4 : Fin 3 → ℕ := (Fin.cases 3 (Fin.cases 3 (fun _ => 9)))
private def W4 : Fin 3 → A → ℕ := (Fin.cases weights (Fin.cases weights (fun _ => w3)))
private def ch4 : (j : Fin 3) → Block 11 sep (e4 j) (W4 j) :=
  (Fin.cases bv0 (Fin.cases bv0 (fun _ => b3)))
private def wt4 : Array ℕ := #[0, 33195100411, 244661373, 13627563957, 0, 13493874366, 0, 4088380797, 0, 58021287223, 0, 0, 0, 0, 0, 6890891397, 0, 0, 0, 0, 0, 0, 0, 6102277044, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1552770, 6363368241, 0, 0, 0, 0, 0, 0, 0, 6627553476, 0, 0, 0, 0, 0, 0]
private def w4 (a : A) : ℕ := wt4[a.val]?.getD 0
private theorem count4 : ∀ a, rowWeight (lookupRow t4 a) W4 = w4 a := by decide
private def b4 : Block 11 sep 15 w4 :=
  Block.join e4 W4 ch4 t4 ok_t4 w4 count4

private def e5 : Fin 3 → ℕ := (Fin.cases 15 (Fin.cases 6 (fun _ => 9)))
private def W5 : Fin 3 → A → ℕ := (Fin.cases w4 (Fin.cases w0 (fun _ => w1)))
private def ch5 : (j : Fin 3) → Block 11 sep (e5 j) (W5 j) :=
  (Fin.cases b4 (Fin.cases b0 (fun _ => b1)))
private def wt5 : Array ℕ := #[0, 0, 62549492591845248048, 2252869540041358605493, 0, 0, 0, 1952508599441872916634, 0, 3416496354669530297563, 0, 381756065708349765, 0, 0, 0, 922449155807166119814, 0, 0, 0, 0, 0, 0, 0, 707132906471319886524, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1118308301661777318, 777053138191673165598, 0, 0, 0, 0, 0, 0, 0, 849622603187193144753, 0, 0, 0, 0, 0, 0]
private def w5 (a : A) : ℕ := wt5[a.val]?.getD 0
private theorem count5 : ∀ a, rowWeight (lookupRow t5 a) W5 = w5 a := by decide
private def b5 : Block 11 sep 30 w5 :=
  Block.join e5 W5 ch5 t5 ok_t5 w5 count5

private def e6 : Fin 3 → ℕ := (Fin.cases 3 (Fin.cases 3 (fun _ => 6)))
private def W6 : Fin 3 → A → ℕ := (Fin.cases weights (Fin.cases weights (fun _ => w0)))
private def ch6 : (j : Fin 3) → Block 11 sep (e6 j) (W6 j) :=
  (Fin.cases bv0 (Fin.cases bv0 (fun _ => b0)))
private def wt6 : Array ℕ := #[0, 260732296, 0, 81957375, 1040148, 82593495, 0, 18013995, 0, 407765230, 0, 0, 0, 0, 0, 34367124, 0, 0, 0, 0, 0, 0, 0, 37672437, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36568002, 0, 0, 0, 0, 0, 0, 3834, 35463729, 0, 0, 0, 0, 0, 0]
private def w6 (a : A) : ℕ := wt6[a.val]?.getD 0
private theorem count6 : ∀ a, rowWeight (lookupRow t6 a) W6 = w6 a := by decide
private def b6 : Block 11 sep 12 w6 :=
  Block.join e6 W6 ch6 t6 ok_t6 w6 count6

private def e7 : Fin 3 → ℕ := (Fin.cases 3 (Fin.cases 3 (fun _ => 3)))
private def W7 : Fin 3 → A → ℕ := (Fin.cases weights (Fin.cases weights (fun _ => weights)))
private def ch7 : (j : Fin 3) → Block 11 sep (e7 j) (W7 j) :=
  (Fin.cases bv0 (Fin.cases bv0 (fun _ => bv0)))
private def wt7 : Array ℕ := #[0, 2051074, 0, 467073, 3645, 468648, 0, 66096, 0, 2867365, 0, 0, 0, 0, 0, 181476, 0, 0, 0, 0, 0, 0, 0, 193005, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 189144, 0, 0, 0, 0, 0, 0, 0, 185310, 0, 0, 0, 0, 0, 0]
private def w7 (a : A) : ℕ := wt7[a.val]?.getD 0
private theorem count7 : ∀ a, rowWeight (lookupRow t7 a) W7 = w7 a := by decide
private def b7 : Block 11 sep 9 w7 :=
  Block.join e7 W7 ch7 t7 ok_t7 w7 count7

private def e8 : Fin 3 → ℕ := (Fin.cases 12 (Fin.cases 9 (fun _ => 6)))
private def W8 : Fin 3 → A → ℕ := (Fin.cases w6 (Fin.cases w7 (fun _ => w0)))
private def ch8 : (j : Fin 3) → Block 11 sep (e8 j) (W8 j) :=
  (Fin.cases b6 (Fin.cases b7 (fun _ => b0)))
private def wt8 : Array ℕ := #[0, 0, 353563968684645972, 16404202910275229233, 0, 0, 0, 12457701585417676824, 0, 23931754928924896297, 0, 2355228725574465, 0, 0, 0, 5679119474570247849, 0, 0, 0, 0, 0, 0, 0, 4476872123273424420, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5475200160325752, 4867872358540676112, 0, 0, 0, 0, 0, 0, 0, 5271376506949756917, 0, 0, 0, 0, 0, 0]
private def w8 (a : A) : ℕ := wt8[a.val]?.getD 0
private theorem count8 : ∀ a, rowWeight (lookupRow t8 a) W8 = w8 a := by decide
private def b8 : Block 11 sep 27 w8 :=
  Block.join e8 W8 ch8 t8 ok_t8 w8 count8

private def e9 : Fin 3 → ℕ := (Fin.cases 21 (Fin.cases 30 (fun _ => 27)))
private def W9 : Fin 3 → A → ℕ := (Fin.cases w2 (Fin.cases w5 (fun _ => w8)))
private def ch9 : (j : Fin 3) → Block 11 sep (e9 j) (W9 j) :=
  (Fin.cases b2 (Fin.cases b5 (fun _ => b8)))
private def wt9 : Array ℕ := #[0, 9544068448071611430562237389938780318519091494899939401, 0, 59732397206880265872837040827228212756377484237827704286, 0, 0, 0, 132991831469013182399264704564146969601548356359927707252, 0, 114431781520735283860143074540155163562614349004802599492, 0, 11628354166297503191089286426318214217532141500954329, 0, 0, 0, 103847942735307458094762633415839643672684562509671773751, 0, 0, 0, 0, 0, 0, 0, 52016621060526057558912612615833909506622695838249696916, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 895100580561676300398253190557226764400893942489337862, 67530135044846673394128499240238101156215486192470905635, 0, 0, 0, 0, 0, 0, 5384746260902509067143175494351930017656385059506944, 84686168564556157030720396229406683312175184695869257494, 0, 0, 0, 0, 0, 10086674136033804344061599364721327739217360225921142041]
private def w9 (a : A) : ℕ := wt9[a.val]?.getD 0
private theorem count9 : ∀ a, rowWeight (lookupRow t9 a) W9 = w9 a := by decide
private def b9 : Block 11 sep 78 w9 :=
  Block.join e9 W9 ch9 t9 ok_t9 w9 count9

private def e10 : Fin 3 → ℕ := (Fin.cases 3 (Fin.cases 3 (fun _ => 3)))
private def W10 : Fin 3 → A → ℕ := (Fin.cases weights (Fin.cases weights (fun _ => weights)))
private def ch10 : (j : Fin 3) → Block 11 sep (e10 j) (W10 j) :=
  (Fin.cases bv0 (Fin.cases bv0 (fun _ => bv0)))
private def wt10 : Array ℕ := #[0, 2051047, 3645, 468675, 0, 467073, 0, 66096, 0, 2867365, 0, 0, 0, 0, 0, 193005, 0, 0, 0, 0, 0, 0, 0, 181476, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 185310, 0, 0, 0, 0, 0, 0, 0, 189144, 0, 0, 0, 0, 0, 0]
private def w10 (a : A) : ℕ := wt10[a.val]?.getD 0
private theorem count10 : ∀ a, rowWeight (lookupRow t10 a) W10 = w10 a := by decide
private def b10 : Block 11 sep 9 w10 :=
  Block.join e10 W10 ch10 t10 ok_t10 w10 count10

private def e11 : Fin 3 → ℕ := (Fin.cases 3 (Fin.cases 9 (fun _ => 3)))
private def W11 : Fin 3 → A → ℕ := (Fin.cases weights (Fin.cases w10 (fun _ => weights)))
private def ch11 : (j : Fin 3) → Block 11 sep (e11 j) (W11 j) :=
  (Fin.cases bv0 (Fin.cases b10 (fun _ => bv0)))
private def wt11 : Array ℕ := #[0, 33192927883, 244661130, 13629736728, 0, 13493810457, 0, 4088444706, 0, 58021287223, 0, 0, 0, 0, 0, 6890891397, 0, 0, 0, 0, 0, 0, 0, 6102277044, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1552770, 6363368241, 0, 0, 0, 0, 0, 0, 0, 6627553476, 0, 0, 0, 0, 0, 0]
private def w11 (a : A) : ℕ := wt11[a.val]?.getD 0
private theorem count11 : ∀ a, rowWeight (lookupRow t11 a) W11 = w11 a := by decide
private def b11 : Block 11 sep 15 w11 :=
  Block.join e11 W11 ch11 t11 ok_t11 w11 count11

private def e12 : Fin 3 → ℕ := (Fin.cases 3 (Fin.cases 3 (fun _ => 15)))
private def W12 : Fin 3 → A → ℕ := (Fin.cases weights (Fin.cases weights (fun _ => w11)))
private def ch12 : (j : Fin 3) → Block 11 sep (e12 j) (W12 j) :=
  (Fin.cases bv0 (Fin.cases bv0 (fun _ => b11)))
private def wt12 : Array ℕ := #[0, 538905206669428, 0, 328149178511733, 10417378552695, 334500478584111, 0, 159932255091561, 0, 1176744395133889, 0, 0, 0, 0, 0, 172480451029212, 0, 0, 0, 0, 0, 0, 0, 206509056384297, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195185730581382, 0, 0, 0, 0, 0, 0, 136197175680, 183697507847919, 0, 0, 0, 0, 0, 0]
private def w12 (a : A) : ℕ := wt12[a.val]?.getD 0
private theorem count12 : ∀ a, rowWeight (lookupRow t12 a) W12 = w12 a := by decide
private def b12 : Block 11 sep 21 w12 :=
  Block.join e12 W12 ch12 t12 ok_t12 w12 count12

private def e13 : Fin 3 → ℕ := (Fin.cases 3 (Fin.cases 3 (fun _ => 21)))
private def W13 : Fin 3 → A → ℕ := (Fin.cases weights (Fin.cases weights (fun _ => w12)))
private def ch13 : (j : Fin 3) → Block 11 sep (e13 j) (W13 j) :=
  (Fin.cases bv0 (Fin.cases bv0 (fun _ => b12)))
private def wt13 : Array ℕ := #[0, 8789885697304860688, 0, 7345035829939549644, 363016209500828865, 7580390979305338002, 0, 5125719289575906837, 0, 23924691014486194369, 0, 0, 0, 0, 0, 4480482039207104196, 0, 0, 0, 0, 0, 0, 0, 5680088452888796331, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5282346484938507138, 0, 0, 0, 0, 0, 0, 7242103110699270, 4874209011104904783, 0, 0, 0, 0, 0, 0]
private def w13 (a : A) : ℕ := wt13[a.val]?.getD 0
private theorem count13 : ∀ a, rowWeight (lookupRow t13 a) W13 = w13 a := by decide
private def b13 : Block 11 sep 27 w13 :=
  Block.join e13 W13 ch13 t13 ok_t13 w13 count13

private def e14 : Fin 2 → ℕ := (Fin.cases 27 (fun _ => 3))
private def W14 : Fin 2 → A → ℕ := (Fin.cases w13 (fun _ => weights))
private def ch14 : (j : Fin 2) → Block 11 sep (e14 j) (W14 j) :=
  (Fin.cases b13 (fun _ => bv0))
private def wt14 : Array ℕ := #[0, 1116315483557717307376, 49391930801444823450, 1130349555705443563242, 0, 1078033844147522497776, 0, 877558138271710480179, 0, 3415435438044208475986, 0, 0, 0, 0, 0, 908942695153401565929, 0, 0, 0, 0, 0, 0, 0, 708002522610867378939, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14491551068672706738, 778534379653669776642, 0, 0, 0, 0, 0, 0, 14622627033314714349, 851155759477163430705, 0, 0, 0, 1089048628502486595, 708024248920199476749, 0]
private def w14 (a : A) : ℕ := wt14[a.val]?.getD 0
private theorem count14 : ∀ a, rowWeight (lookupRow t14 a) W14 = w14 a := by decide
private def b14 : Block 11 sep 30 w14 :=
  Block.join e14 W14 ch14 t14 ok_t14 w14 count14

private def e15 : Fin 3 → ℕ := (Fin.cases 3 (Fin.cases 3 (fun _ => 3)))
private def W15 : Fin 3 → A → ℕ := (Fin.cases weights (Fin.cases weights (fun _ => weights)))
private def ch15 : (j : Fin 3) → Block 11 sep (e15 j) (W15 j) :=
  (Fin.cases bv0 (Fin.cases bv0 (fun _ => bv0)))
private def wt15 : Array ℕ := #[0, 2051074, 3645, 468648, 0, 467073, 0, 66096, 0, 2867365, 0, 0, 0, 0, 0, 193005, 0, 0, 0, 0, 0, 0, 0, 181476, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 185310, 0, 0, 0, 0, 0, 0, 0, 189144, 0, 0, 0, 0, 0, 0]
private def w15 (a : A) : ℕ := wt15[a.val]?.getD 0
private theorem count15 : ∀ a, rowWeight (lookupRow t15 a) W15 = w15 a := by decide
private def b15 : Block 11 sep 9 w15 :=
  Block.join e15 W15 ch15 t15 ok_t15 w15 count15

private def e16 : Fin 3 → ℕ := (Fin.cases 9 (Fin.cases 3 (fun _ => 3)))
private def W16 : Fin 3 → A → ℕ := (Fin.cases w15 (Fin.cases weights (fun _ => weights)))
private def ch16 : (j : Fin 3) → Block 11 sep (e16 j) (W16 j) :=
  (Fin.cases b15 (Fin.cases bv0 (fun _ => bv0)))
private def wt16 : Array ℕ := #[0, 33193363366, 244661373, 13629301002, 0, 13493874366, 0, 4088380797, 0, 58021287223, 0, 0, 0, 0, 0, 6890891397, 0, 0, 0, 0, 0, 0, 0, 6102277044, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1552770, 6363368241, 0, 0, 0, 0, 0, 0, 0, 6627553476, 0, 0, 0, 0, 0, 0]
private def w16 (a : A) : ℕ := wt16[a.val]?.getD 0
private theorem count16 : ∀ a, rowWeight (lookupRow t16 a) W16 = w16 a := by decide
private def b16 : Block 11 sep 15 w16 :=
  Block.join e16 W16 ch16 t16 ok_t16 w16 count16

private def e17 : Fin 2 → ℕ := (Fin.cases 15 (fun _ => 3))
private def W17 : Fin 2 → A → ℕ := (Fin.cases w16 (fun _ => weights))
private def ch17 : (j : Fin 2) → Block 11 sep (e17 j) (W17 j) :=
  (Fin.cases b16 (fun _ => bv0))
private def wt17 : Array ℕ := #[0, 4215557147482, 33278605038, 2175199833114, 0, 2133907184070, 0, 836923793877, 0, 8260429443976, 0, 0, 0, 0, 0, 1191603997395, 0, 0, 0, 0, 0, 0, 0, 1040587201917, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18531982782, 1096752256614, 0, 0, 0, 0, 0, 0, 19090104723, 1153365946821, 0, 0, 0, 0, 0, 0]
private def w17 (a : A) : ℕ := wt17[a.val]?.getD 0
private theorem count17 : ∀ a, rowWeight (lookupRow t17 a) W17 = w17 a := by decide
private def b17 : Block 11 sep 18 w17 :=
  Block.join e17 W17 ch17 t17 ok_t17 w17 count17

private def e18 : Fin 2 → ℕ := (Fin.cases 18 (fun _ => 3))
private def W18 : Fin 2 → A → ℕ := (Fin.cases w17 (fun _ => weights))
private def ch18 : (j : Fin 2) → Block 11 sep (e18 j) (W18 j) :=
  (Fin.cases b17 (fun _ => bv0))
private def wt18 : Array ℕ := #[0, 535433028044383, 4525890285168, 337641511068369, 0, 328151391360858, 0, 160135913266821, 0, 1176712899166060, 0, 0, 0, 0, 0, 200752629346182, 0, 0, 0, 0, 0, 0, 0, 172544671004142, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5808899109141, 183810365540958, 0, 0, 0, 0, 0, 0, 6056647588854, 195141112226724, 0, 0, 183910201356072, 0, 0, 0]
private def w18 (a : A) : ℕ := wt18[a.val]?.getD 0
private theorem count18 : ∀ a, rowWeight (lookupRow t18 a) W18 = w18 a := by decide
private def b18 : Block 11 sep 21 w18 :=
  Block.join e18 W18 ch18 t18 ok_t18 w18 count18

private def e19 : Fin 3 → ℕ := (Fin.cases 6 (Fin.cases 15 (fun _ => 3)))
private def W19 : Fin 3 → A → ℕ := (Fin.cases w0 (Fin.cases w16 (fun _ => weights)))
private def ch19 : (j : Fin 3) → Block 11 sep (e19 j) (W19 j) :=
  (Fin.cases b0 (Fin.cases b16 (fun _ => bv0)))
private def wt19 : Array ℕ := #[0, 0, 1943277840363852, 119562882063772042, 0, 0, 0, 78592833263524590, 0, 167756628409158973, 0, 1566574755021, 0, 0, 0, 34516993596769581, 0, 0, 0, 0, 0, 0, 0, 28011413037659073, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24946300111239, 30147675364981572, 0, 0, 0, 0, 0, 0, 0, 32349146273976003, 0, 0, 0, 0, 0, 0]
private def w19 (a : A) : ℕ := wt19[a.val]?.getD 0
private theorem count19 : ∀ a, rowWeight (lookupRow t19 a) W19 = w19 a := by decide
private def b19 : Block 11 sep 24 w19 :=
  Block.join e19 W19 ch19 t19 ok_t19 w19 count19

private def e20 : Fin 2 → ℕ := (Fin.cases 24 (fun _ => 3))
private def W20 : Fin 2 → A → ℕ := (Fin.cases w19 (fun _ => weights))
private def ch20 : (j : Fin 2) → Block 11 sep (e20 j) (W20 j) :=
  (Fin.cases b19 (fun _ => bv0))
private def wt20 : Array ℕ := #[0, 0, 348320025402461091, 16381597141750846186, 0, 0, 0, 12472101600685347645, 0, 23930826748136239528, 0, 222453615212982, 0, 0, 0, 5676961914658075626, 0, 0, 0, 0, 0, 0, 0, 4480965375475399002, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3392696815128504, 4874907329850806010, 0, 0, 0, 0, 0, 0, 0, 5284339121048942070, 0, 0, 0, 0, 0, 0]
private def w20 (a : A) : ℕ := wt20[a.val]?.getD 0
private theorem count20 : ∀ a, rowWeight (lookupRow t20 a) W20 = w20 a := by decide
private def b20 : Block 11 sep 27 w20 :=
  Block.join e20 W20 ch20 t20 ok_t20 w20 count20

private def e21 : Fin 2 → ℕ := (Fin.cases 27 (fun _ => 3))
private def W21 : Fin 2 → A → ℕ := (Fin.cases w20 (fun _ => weights))
private def ch21 : (j : Fin 2) → Block 11 sep (e21 j) (W21 j) :=
  (Fin.cases b20 (fun _ => bv0))
private def wt21 : Array ℕ := #[0, 0, 60824597671606290894, 2248063644611557096939, 0, 0, 0, 1955889106375133024199, 0, 3416253911416373262073, 0, 31588413360243444, 0, 0, 0, 921985601598328343601, 0, 0, 0, 0, 0, 0, 0, 708089563561915376868, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 491941038193633080, 778654043072775590034, 0, 0, 0, 0, 0, 0, 0, 852646374786057736764, 0, 0, 0, 0, 0, 0]
private def w21 (a : A) : ℕ := wt21[a.val]?.getD 0
private theorem count21 : ∀ a, rowWeight (lookupRow t21 a) W21 = w21 a := by decide
private def b21 : Block 11 sep 30 w21 :=
  Block.join e21 W21 ch21 t21 ok_t21 w21 count21

private def e22 : Fin 2 → ℕ := (Fin.cases 30 (fun _ => 3))
private def W22 : Fin 2 → A → ℕ := (Fin.cases w21 (fun _ => weights))
private def ch22 : (j : Fin 2) → Block 11 sep (e22 j) (W22 j) :=
  (Fin.cases b21 (fun _ => bv0))
private def wt22 : Array ℕ := #[0, 0, 10397889797138782591428, 309050128616251287562885, 0, 0, 0, 303836493225898302381306, 0, 488056580784174887848183, 0, 4485554697154569048, 0, 0, 0, 148216021494966614495652, 0, 0, 0, 0, 0, 0, 0, 110797479760041103301475, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 71331450538076796600, 123153597979801580341149, 0, 0, 0, 0, 0, 0, 0, 136218448207445818387101, 0, 0, 0, 0, 0, 0]
private def w22 (a : A) : ℕ := wt22[a.val]?.getD 0
private theorem count22 : ∀ a, rowWeight (lookupRow t22 a) W22 = w22 a := by decide
private def b22 : Block 11 sep 33 w22 :=
  Block.join e22 W22 ch22 t22 ok_t22 w22 count22

private def e23 : Fin 2 → ℕ := (Fin.cases 33 (fun _ => 3))
private def W23 : Fin 2 → A → ℕ := (Fin.cases w22 (fun _ => weights))
private def ch23 : (j : Fin 2) → Block 11 sep (e23 j) (W23 j) :=
  (Fin.cases b22 (fun _ => bv0))
private def wt23 : Array ℕ := #[0, 0, 1746719446042611972728433, 42569060021133415459069312, 0, 0, 0, 46837742675301515433355335, 0, 69779889661893241729410370, 0, 636948766995948804816, 0, 0, 0, 23626382701714168793280885, 0, 0, 0, 0, 0, 0, 0, 17197411868278361332353999, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10343060328021135507000, 19321441449423753813011154, 0, 0, 0, 0, 0, 0, 0, 21585305526371573070697641, 0, 0, 0, 0, 0, 0]
private def w23 (a : A) : ℕ := wt23[a.val]?.getD 0
private theorem count23 : ∀ a, rowWeight (lookupRow t23 a) W23 = w23 a := by decide
private def b23 : Block 11 sep 36 w23 :=
  Block.join e23 W23 ch23 t23 ok_t23 w23 count23

private def e24 : Fin 3 → ℕ := (Fin.cases 3 (Fin.cases 3 (fun _ => 6)))
private def W24 : Fin 3 → A → ℕ := (Fin.cases weights (Fin.cases weights (fun _ => w0)))
private def ch24 : (j : Fin 3) → Block 11 sep (e24 j) (W24 j) :=
  (Fin.cases bv0 (Fin.cases bv0 (fun _ => b0)))
private def wt24 : Array ℕ := #[0, 260724385, 1040148, 82601406, 0, 81957375, 0, 18013995, 0, 407765230, 0, 0, 0, 0, 0, 37672437, 0, 0, 0, 0, 0, 0, 0, 34367124, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3834, 35463729, 0, 0, 0, 0, 0, 0, 0, 36568002, 0, 0, 0, 0, 0, 0]
private def w24 (a : A) : ℕ := wt24[a.val]?.getD 0
private theorem count24 : ∀ a, rowWeight (lookupRow t24 a) W24 = w24 a := by decide
private def b24 : Block 11 sep 12 w24 :=
  Block.join e24 W24 ch24 t24 ok_t24 w24 count24

private def e25 : Fin 3 → ℕ := (Fin.cases 12 (Fin.cases 9 (fun _ => 9)))
private def W25 : Fin 3 → A → ℕ := (Fin.cases w24 (Fin.cases w10 (fun _ => w3)))
private def ch25 : (j : Fin 3) → Block 11 sep (e25 j) (W25 j) :=
  (Fin.cases b24 (Fin.cases b10 (fun _ => b3)))
private def wt25 : Array ℕ := #[0, 0, 62984821927413161223, 6318111728681988138, 0, 0, 0, 4199392509823568799577, 0, 3416365127904351875260, 0, 691510566219699825, 0, 0, 0, 922663449111257586066, 0, 0, 0, 0, 0, 0, 0, 706926745601527275300, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1100397934552573224, 776672813449519450185, 0, 0, 0, 0, 0, 0, 0, 848880807468951949770, 0, 0, 0, 0, 0, 0]
private def w25 (a : A) : ℕ := wt25[a.val]?.getD 0
private theorem count25 : ∀ a, rowWeight (lookupRow t25 a) W25 = w25 a := by decide
private def b25 : Block 11 sep 30 w25 :=
  Block.join e25 W25 ch25 t25 ok_t25 w25 count25

private def e26 : Fin 2 → ℕ := (Fin.cases 3 (fun _ => 3))
private def W26 : Fin 2 → A → ℕ := (Fin.cases weights (fun _ => weights))
private def ch26 : (j : Fin 2) → Block 11 sep (e26 j) (W26 j) :=
  (Fin.cases bv0 (fun _ => bv0))
private def wt26 : Array ℕ := #[0, 16129, 0, 1224, 9, 0, 0, 3681, 0, 20173, 0, 0, 0, 0, 0, 852, 0, 0, 0, 0, 0, 0, 0, 879, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 870, 0, 0, 0, 0, 0, 0, 0, 861, 0, 0, 0, 0, 0, 0]
private def w26 (a : A) : ℕ := wt26[a.val]?.getD 0
private theorem count26 : ∀ a, rowWeight (lookupRow t26 a) W26 = w26 a := by decide
private def b26 : Block 11 sep 6 w26 :=
  Block.join e26 W26 ch26 t26 ok_t26 w26 count26

private def e27 : Fin 3 → ℕ := (Fin.cases 3 (Fin.cases 3 (fun _ => 6)))
private def W27 : Fin 3 → A → ℕ := (Fin.cases weights (Fin.cases weights (fun _ => w26)))
private def ch27 : (j : Fin 3) → Block 11 sep (e27 j) (W27 j) :=
  (Fin.cases bv0 (Fin.cases bv0 (fun _ => b26)))
private def wt27 : Array ℕ := #[0, 260724385, 1040148, 0, 0, 60816447, 0, 121756329, 0, 407765230, 0, 0, 0, 0, 0, 37672437, 0, 0, 0, 0, 0, 0, 0, 34367124, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3834, 35463729, 0, 0, 0, 0, 0, 0, 0, 36568002, 0, 0, 0, 0, 0, 0]
private def w27 (a : A) : ℕ := wt27[a.val]?.getD 0
private theorem count27 : ∀ a, rowWeight (lookupRow t27 a) W27 = w27 a := by decide
private def b27 : Block 11 sep 12 w27 :=
  Block.join e27 W27 ch27 t27 ok_t27 w27 count27

private def e28 : Fin 3 → ℕ := (Fin.cases 3 (Fin.cases 12 (fun _ => 3)))
private def W28 : Fin 3 → A → ℕ := (Fin.cases weights (Fin.cases w27 (fun _ => weights)))
private def ch28 : (j : Fin 3) → Block 11 sep (e28 j) (W28 j) :=
  (Fin.cases bv0 (Fin.cases b27 (fun _ => bv0)))
private def wt28 : Array ℕ := #[0, 4225667608567, 52373775987, 0, 0, 1741995623007, 0, 3393814670838, 0, 8260381168732, 0, 0, 0, 0, 0, 1210003556976, 0, 0, 0, 0, 0, 0, 0, 1040396297580, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 517145256, 1096425545598, 0, 0, 0, 0, 0, 0, 0, 1153487312820, 0, 0, 0, 0, 0, 0]
private def w28 (a : A) : ℕ := wt28[a.val]?.getD 0
private theorem count28 : ∀ a, rowWeight (lookupRow t28 a) W28 = w28 a := by decide
private def b28 : Block 11 sep 18 w28 :=
  Block.join e28 W28 ch28 t28 ok_t28 w28 count28

private def e29 : Fin 3 → ℕ := (Fin.cases 36 (Fin.cases 30 (fun _ => 18)))
private def W29 : Fin 3 → A → ℕ := (Fin.cases w23 (Fin.cases w25 (fun _ => w28)))
private def ch29 : (j : Fin 3) → Block 11 sep (e29 j) (W29 j) :=
  (Fin.cases b23 (Fin.cases b25 (fun _ => b28)))
private def wt29 : Array ℕ := #[0, 0, 207836437308137102763201204675899527775203143738858932378370, 676809941880554429852243747881944840330559008262854102164184, 0, 0, 0, 3518958356923949958456202113120924478418105208936321374658508, 0, 2376614115116285305259488190477984754564020096970004785318412, 0, 25573155956748273305511667895385184991280449591080185079254, 0, 0, 0, 2390684439934125781773335782972513648178875363544776491040428, 0, 0, 0, 0, 0, 0, 0, 1140821561424174131719213243758413231639003458930503163357680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 22072037619693109915463041808663668833079703763333002677896, 1513314624393349162312704697216354552932134768681792816424120, 0, 0, 0, 0, 0, 0, 0, 1931273450800019544176746914502197769710132314691824480802420, 0, 0, 0, 0, 0, 0]
private def w29 (a : A) : ℕ := wt29[a.val]?.getD 0
private theorem count29 : ∀ a, rowWeight (lookupRow t29 a) W29 = w29 a := by decide
private def b29 : Block 11 sep 84 w29 :=
  Block.join e29 W29 ch29 t29 ok_t29 w29 count29

private def e30 : Fin 4 → ℕ := (Fin.cases 78 (Fin.cases 30 (Fin.cases 21 (fun _ => 84))))
private def W30 : Fin 4 → A → ℕ := (Fin.cases w9 (Fin.cases w14 (Fin.cases w18 (fun _ => w29))))
private def ch30 : (j : Fin 4) → Block 11 sep (e30 j) (W30 j) :=
  (Fin.cases b9 (Fin.cases b14 (Fin.cases b18 (fun _ => b29))))
def M : ℕ := 15591194246977457486822150367534232276123952047749162389551550971606709971094077052406055780121893311214858780147418242315382686838337835603453486452667408
private theorem countFinal : rowWeight t30 W30 = M := by decide
theorem independence : M ≤ alpha 11 213 :=
  Block.finish e30 W30 ch30 t30 ok_t30 M countFinal

end OddCycle.Certificate
