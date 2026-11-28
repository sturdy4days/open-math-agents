import PrimeRows
import RankScalar

/-! Check the rounded bounds for 200 blocks of one hundred integers. -/
namespace UnitaryCost.RankCut8

def scenario : Scenario := ⟨false,false,false,true⟩

def values : Array ℕ := #[
  1000000000000, 1261926488206, 1342154874928, 1380493659897, 1412325990600, 1437105720538, 1449829541908, 1467459791805,
  1482682104678, 1494454753734, 1503449671513, 1514342667074, 1520626284380, 1528674975121, 1533981903462, 1541811445794,
  1547284171902, 1554161332143, 1559805657248, 1563635606224, 1567211861245, 1570667414805, 1574596059173, 1578921008625,
  1583056909213, 1584751392035, 1588016690276, 1591119581198, 1595122180355, 1597053879641, 1598440523908, 1601105253114,
  1603671664881, 1605325312746, 1608534713817, 1610069922712, 1612691084586, 1615584037372, 1617688927746, 1619381851995,
  1621036157383, 1622950033821, 1624502216009, 1626612748620, 1627784640497, 1628641184132, 1630581145706, 1632201569179,
  1633509650769, 1634536953313, 1636771276875, 1637742507069, 1639164980004, 1639860680215, 1640311461339, 1642070664791,
  1643569126311, 1644818089826, 1645836759573, 1647031659909, 1647421706768, 1648560781805, 1649488382414, 1650579346295,
  1651996714332, 1652689782964, 1653537306671, 1654698824599, 1655512135412, 1656306893397, 1657083470178, 1657692567915,
  1658138986401, 1658869784572, 1659583871927, 1660282803548, 1660967148905, 1661904469303, 1662562845303, 1662946989668,
  1663576757494, 1664070396306, 1664674127017, 1665503485399, 1666201278727, 1666771377486, 1667440417967, 1668096742036,
  1668849751833, 1669480476183, 1669789975701, 1670397628573, 1671190271449, 1671480610736, 1672051149070, 1672519559547,
  1672703342496, 1673421429349, 1673948722585, 1674466768830, 1674975423472, 1675306439878, 1675631804314, 1675870362791,
  1676339442880, 1676645567216, 1677021666610, 1677389244594, 1677750489575, 1678033186752, 1678449446493, 1678720520215,
  1679187006759, 1679512427715, 1679833179295, 1680082804402, 1680328516443, 1680508762206, 1680746043406, 1681093205196,
  1681376359732, 1681653122003, 1681816335157, 1682082108407, 1682342192728, 1682648724883, 1682998441341, 1683243789397,
  1683578670600, 1683813021386, 1683996095450, 1684220144575, 1684394734068, 1684608559540, 1684818303663, 1684982904305,
  1685182922099, 1685417298378, 1685609172672, 1685721365036, 1685904406906, 1686047249574, 1686186694737, 1686322390424,
  1686455179585, 1686682433497, 1686871969816, 1686933287438, 1687113233266, 1687259467656, 1687373590644, 1687512194570,
  1687619945035, 1687777248933, 1687956335162, 1688030665144, 1688103103305, 1688291302851, 1688382510553, 1688492926023,
  1688643710288, 1688747218109, 1688807196083, 1688885011041, 1688960124485, 1689033320247, 1689086114443, 1689187848900,
  1689253541866, 1689300891811, 1689407136192, 1689495069373, 1689537096973, 1689617901228, 1689694950405, 1689793728892,
  1689864234118, 1689897901288, 1689951448041, 1690002276194, 1690069781384, 1690106225055, 1690157751675, 1690206768092,
  1690252543612, 1690302088691, 1690335281700, 1690359422234, 1690375907588, 1690381020857, 1690399828687, 1690420684431,
  1690428076896, 1690454895817, 1690466208198, 1690485061349, 1690493074718, 1690500476959, 1690503700016, 1690508408353,
  1690508904234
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
  change (1000000000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p) ≤ 1690508904234 at bound
  have ratio : (∏ p ∈ Finset.range 20000, rankBonus scenario p) ≤ 1690508904234/1000000000000 := by linarith
  have hN : 0 ≤ ∏ p ∈ Finset.range 20000, rankBonus scenario p :=
    Finset.prod_nonneg fun p _ => (by norm_num : (0:ℚ)≤1).trans (rankBonus_ge_one _ _)
  calc (1000001/1000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*base2^1039*charge^(limit scenario) =
         ((1000001/1000000)*base2^1039)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*charge^(limit scenario) := by ring
       _ ≤ (10533228/10000000)*(1690508904234/1000000000000)*charge^(limit scenario) :=
         mul_le_mul_of_nonneg_right (mul_le_mul scalar1040 ratio hN (by norm_num)) (by norm_num [charge])
       _ < 2 := by decide +kernel

end UnitaryCost.RankCut8
