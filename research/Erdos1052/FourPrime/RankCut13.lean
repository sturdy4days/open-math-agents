import PrimeRows
import RankScalar

/-! Check the rounded bounds for 200 blocks of one hundred integers. -/
namespace UnitaryCost.RankCut13

def scenario : Scenario := ⟨true,false,true,true⟩

def values : Array ℕ := #[
  1000000000000, 1372137964733, 1407552103369, 1441536435564, 1466358531758, 1482316408406, 1492900750179, 1508693001342,
  1516382693254, 1523309939910, 1530889336192, 1537765570156, 1541554074918, 1547418750982, 1551759197804, 1556709431852,
  1560395054785, 1563870750058, 1567117256118, 1570208044715, 1573091082785, 1575173296955, 1577806284152, 1580283208964,
  1583838927391, 1585534247275, 1587704676194, 1589780738396, 1592773943228, 1594219801913, 1595603985489, 1596491161091,
  1598191550018, 1599428766100, 1601818625711, 1602587644396, 1604451558275, 1606610394261, 1607654602964, 1608666050070,
  1609979110274, 1611245433992, 1612169526456, 1613962203646, 1614833570475, 1615683299230, 1617056202081, 1618395250757,
  1618656980464, 1619422780001, 1620898867099, 1621621230076, 1622561681771, 1623019917726, 1623466069494, 1624337216325,
  1625397983403, 1626015593874, 1626620865431, 1627408549051, 1627601929811, 1628727300883, 1629462365008, 1630359873764,
  1631410073405, 1631923841635, 1632425729305, 1633244456688, 1633724438261, 1634351137008, 1634810992573, 1635111815415,
  1635257879164, 1635978592855, 1636400514410, 1636815361878, 1637221200342, 1637750100599, 1638269683172, 1638522186199,
  1639142704209, 1639386942679, 1639863220444, 1640330270933, 1640789014579, 1641237541455, 1641566902615, 1641997983410,
  1642422642647, 1642939657387, 1643244236588, 1643742772210, 1644230474637, 1644516130145, 1644889505422, 1645166680382,
  1645347457690, 1645701544562, 1646047199078, 1646386757011, 1646720225585, 1646801040217, 1647041098307, 1647197138143,
  1647428386554, 1647503614778, 1647873177148, 1648234366222, 1648376274129, 1648654021818, 1648925999161, 1649125643703,
  1649452563927, 1649580357107, 1649832257945, 1650016336695, 1650257651516, 1650376002844, 1650550715880, 1650834744951,
  1651057298737, 1651219975228, 1651326431873, 1651535574876, 1651740094805, 1651990524721, 1652236544854, 1652429084596,
  1652664247861, 1652802512106, 1652892745527, 1653024699668, 1653153086102, 1653278423100, 1653360701152, 1653481886839,
  1653639231229, 1653830922491, 1653906672477, 1653980284162, 1654124427275, 1654229375541, 1654297732553, 1654397248718,
  1654495266977, 1654622865498, 1654777676190, 1654837827188, 1654955795915, 1655070687793, 1655126370937, 1655262326019,
  1655341442823, 1655444518095, 1655545010684, 1655593459811, 1655640878731, 1655756406698, 1655823443914, 1655888691627,
  1655994230515, 1656075481556, 1656114807096, 1656172000696, 1656227290780, 1656299067974, 1656316191770, 1656399581735,
  1656431790257, 1656462906613, 1656567085730, 1656638858870, 1656666061735, 1656705660624, 1656743467572, 1656804085145,
  1656827041412, 1656849068758, 1656891062156, 1656930860508, 1656968798816, 1656995543020, 1657020921874, 1657053177506,
  1657090747855, 1657125263496, 1657157805003, 1657175612139, 1657191773865, 1657191773865, 1657201020816, 1657213102096,
  1657220349339, 1657236647616, 1657244772508, 1657256291265, 1657264147121, 1657265464483, 1657268624174, 1657272483217,
  1657272940338
]

def w (j : ℕ) := values.getD j 0

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def verifiedRow (j : ℕ) : Prop := rankRunList scenario (w j) (primeRow j) ≤ w (j+1)

instance (j : ℕ) : Decidable (verifiedRow j) := inferInstanceAs (Decidable (rankRunList scenario (w j) (primeRow j) ≤ w (j+1)))

theorem band0 : ∀ k : Fin 10, verifiedRow (0+k.val) := by decide +kernel
theorem band1 : ∀ k : Fin 10, verifiedRow (10+k.val) := by decide +kernel
theorem band2 : ∀ k : Fin 10, verifiedRow (20+k.val) := by decide +kernel
theorem band3 : ∀ k : Fin 10, verifiedRow (30+k.val) := by decide +kernel
theorem band4 : ∀ k : Fin 10, verifiedRow (40+k.val) := by decide +kernel
theorem band5 : ∀ k : Fin 10, verifiedRow (50+k.val) := by decide +kernel
theorem band6 : ∀ k : Fin 10, verifiedRow (60+k.val) := by decide +kernel
theorem band7 : ∀ k : Fin 10, verifiedRow (70+k.val) := by decide +kernel
theorem band8 : ∀ k : Fin 10, verifiedRow (80+k.val) := by decide +kernel
theorem band9 : ∀ k : Fin 10, verifiedRow (90+k.val) := by decide +kernel
theorem band10 : ∀ k : Fin 10, verifiedRow (100+k.val) := by decide +kernel
theorem band11 : ∀ k : Fin 10, verifiedRow (110+k.val) := by decide +kernel
theorem band12 : ∀ k : Fin 10, verifiedRow (120+k.val) := by decide +kernel
theorem band13 : ∀ k : Fin 10, verifiedRow (130+k.val) := by decide +kernel
theorem band14 : ∀ k : Fin 10, verifiedRow (140+k.val) := by decide +kernel
theorem band15 : ∀ k : Fin 10, verifiedRow (150+k.val) := by decide +kernel
theorem band16 : ∀ k : Fin 10, verifiedRow (160+k.val) := by decide +kernel
theorem band17 : ∀ k : Fin 10, verifiedRow (170+k.val) := by decide +kernel
theorem band18 : ∀ k : Fin 10, verifiedRow (180+k.val) := by decide +kernel
theorem band19 : ∀ k : Fin 10, verifiedRow (190+k.val) := by decide +kernel

theorem compressed (i : Fin 200) : rankRunList scenario (w i) (primeRow i) ≤ w (i.val+1) := by
  apply of_ten_bands (P:=verifiedRow)
  intro j
  fin_cases j
  · exact band0
  · exact band1
  · exact band2
  · exact band3
  · exact band4
  · exact band5
  · exact band6
  · exact band7
  · exact band8
  · exact band9
  · exact band10
  · exact band11
  · exact band12
  · exact band13
  · exact band14
  · exact band15
  · exact band16
  · exact band17
  · exact band18
  · exact band19

theorem verified (j : Fin 200) : rankRunList scenario (w j) (candidateBlock j) ≤ w (j.val+1) := by
  rw [← primeRows_certified j]
  exact compressed j

theorem certificate : (1000001/1000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*base2^1039*charge^(limit scenario) < 2 := by
  have bound := rankJoin scenario w 200 (fun j hj => verified ⟨j,hj⟩)
  change (1000000000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p) ≤ 1657272940338 at bound
  have ratio : (∏ p ∈ Finset.range 20000, rankBonus scenario p) ≤ 1657272940338/1000000000000 := by linarith
  have hN : 0 ≤ ∏ p ∈ Finset.range 20000, rankBonus scenario p :=
    Finset.prod_nonneg fun p _ => (by norm_num : (0:ℚ)≤1).trans (rankBonus_ge_one _ _)
  calc (1000001/1000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*base2^1039*charge^(limit scenario) =
         ((1000001/1000000)*base2^1039)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*charge^(limit scenario) := by ring
       _ ≤ (10533228/10000000)*(1657272940338/1000000000000)*charge^(limit scenario) :=
         mul_le_mul_of_nonneg_right (mul_le_mul scalar1040 ratio hN (by norm_num)) (by norm_num [charge])
       _ < 2 := by decide +kernel

end UnitaryCost.RankCut13
