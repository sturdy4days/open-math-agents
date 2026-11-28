import PrimeRows
import RankScalar

/-! Check the rounded bounds for 200 blocks of one hundred integers. -/
namespace UnitaryCost.RankCut3

def scenario : Scenario := ⟨true,true,false,false⟩

def values : Array ℕ := #[
  1000000000000, 1383910135095, 1442695562211, 1471005845569, 1495902897724, 1508773439462, 1522131791222, 1535896266992,
  1543724611852, 1548882761154, 1555007667350, 1560541887710, 1565708744814, 1571606025679, 1576014316825, 1580055533304,
  1582865494895, 1586408135596, 1590550359688, 1593687364845, 1595890177991, 1598701009384, 1601366925944, 1604526810377,
  1608137078153, 1609858406450, 1612620954970, 1614715773398, 1617755925376, 1620195061884, 1621133899973, 1622489420052,
  1623346393949, 1624603083278, 1627039323530, 1627820450445, 1629336590930, 1632259403535, 1632971426311, 1634002087172,
  1635335827705, 1636946660573, 1637885493379, 1639407227505, 1640292331923, 1641150492155, 1642262315368, 1643622236672,
  1644149532580, 1644923164698, 1646422495133, 1646909931738, 1648101565467, 1648796743912, 1649024042240, 1649910251602,
  1650987398671, 1651617833022, 1652438008840, 1653238194292, 1653629710971, 1654773078403, 1655519897300, 1656250467489,
  1657319549871, 1657843867502, 1658522944963, 1659021614426, 1659671568496, 1660308220595, 1661085237562, 1661237556900,
  1661385954449, 1661971640326, 1662399893991, 1662821332618, 1663369905175, 1663907252707, 1664303356998, 1664431529218,
  1664810676007, 1665183170943, 1665546140387, 1666020360209, 1666486288484, 1666941839979, 1667277589755, 1667605417632,
  1668035518886, 1668560596248, 1668869925232, 1669274249804, 1669867903246, 1670158012796, 1670441831108, 1670629517591,
  1670721633862, 1671170277470, 1671521281304, 1671780530318, 1672119750384, 1672119750384, 1672282797598, 1672520879279,
  1672755399741, 1672907806169, 1673133348146, 1673500073870, 1673716290520, 1673998647375, 1674274805804, 1674477519466,
  1674809465409, 1675004263837, 1675131916893, 1675380843389, 1675687146684, 1675807321736, 1675925663247, 1676214058875,
  1676383467253, 1676659894383, 1676767991178, 1676927614418, 1677135278801, 1677339101677, 1677687841742, 1677785968728,
  1677977355001, 1678070778730, 1678161730229, 1678295701650, 1678469793419, 1678597049852, 1678638564232, 1678761323327,
  1678920526045, 1679115147935, 1679192056008, 1679229713416, 1679376056998, 1679447327999, 1679586026313, 1679653780882,
  1679753295517, 1679883325956, 1680040260970, 1680101330260, 1680191143961, 1680307787752, 1680364319972, 1680475017154,
  1680555339054, 1680633572876, 1680786480066, 1680835667879, 1680883600601, 1681000889965, 1681068949264, 1681135191776,
  1681242577506, 1681304425103, 1681324716414, 1681363489381, 1681419620465, 1681492638291, 1681527443738, 1681594901015,
  1681627599456, 1681659189120, 1681750003983, 1681822868210, 1681850792871, 1681890993743, 1681929241020, 1681977922198,
  1682001227267, 1682023589301, 1682066381417, 1682096723287, 1682135237811, 1682171510385, 1682205995910, 1682238741797,
  1682269405069, 1682297679982, 1682330715807, 1682342758006, 1682353734311, 1682353734311, 1682358287337, 1682366500821,
  1682373858063, 1682390376365, 1682395722539, 1682409808057, 1682415683626, 1682420087921, 1682422243737, 1682426161352,
  1682426498957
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
  change (1000000000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p) ≤ 1682426498957 at bound
  have ratio : (∏ p ∈ Finset.range 20000, rankBonus scenario p) ≤ 1682426498957/1000000000000 := by linarith
  have hN : 0 ≤ ∏ p ∈ Finset.range 20000, rankBonus scenario p :=
    Finset.prod_nonneg fun p _ => (by norm_num : (0:ℚ)≤1).trans (rankBonus_ge_one _ _)
  calc (1000001/1000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*base2^1039*charge^(limit scenario) =
         ((1000001/1000000)*base2^1039)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*charge^(limit scenario) := by ring
       _ ≤ (10533228/10000000)*(1682426498957/1000000000000)*charge^(limit scenario) :=
         mul_le_mul_of_nonneg_right (mul_le_mul scalar1040 ratio hN (by norm_num)) (by norm_num [charge])
       _ < 2 := by decide +kernel

end UnitaryCost.RankCut3
