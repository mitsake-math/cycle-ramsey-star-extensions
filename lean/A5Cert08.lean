import A5Cert07
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c1606 : p 0 6 → p 0 4 → p 3 4 → p 2 3 → p 2 5 → p 5 6 → False :=
  (h 0 4 3 2 5 6 (by decide)).1
theorem c1607 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 3 4 → ¬ p 2 3 → ¬ p 2 6 → ¬ p 5 6 → False :=
  (h 0 4 3 2 6 5 (by decide)).2
theorem c1608 : p 0 5 → p 0 4 → p 3 4 → p 2 3 → p 2 6 → p 5 6 → False :=
  (h 0 4 3 2 6 5 (by decide)).1
theorem c1609 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 3 4 → ¬ p 3 5 → ¬ p 2 5 → ¬ p 2 6 → False :=
  (h 0 4 3 5 2 6 (by decide)).2
theorem c1610 : p 0 6 → p 0 4 → p 3 4 → p 3 5 → p 2 5 → p 2 6 → False :=
  (h 0 4 3 5 2 6 (by decide)).1
theorem c1611 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 3 4 → ¬ p 3 6 → ¬ p 2 6 → ¬ p 2 5 → False :=
  (h 0 4 3 6 2 5 (by decide)).2
theorem c1612 : p 0 5 → p 0 4 → p 3 4 → p 3 6 → p 2 6 → p 2 5 → False :=
  (h 0 4 3 6 2 5 (by decide)).1
theorem c1613 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 4 5 → ¬ p 2 5 → ¬ p 2 3 → ¬ p 3 6 → False :=
  (h 0 4 5 2 3 6 (by decide)).2
theorem c1614 : p 0 6 → p 0 4 → p 4 5 → p 2 5 → p 2 3 → p 3 6 → False :=
  (h 0 4 5 2 3 6 (by decide)).1
theorem c1615 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 4 5 → ¬ p 3 5 → ¬ p 2 3 → ¬ p 2 6 → False :=
  (h 0 4 5 3 2 6 (by decide)).2
theorem c1616 : p 0 6 → p 0 4 → p 4 5 → p 3 5 → p 2 3 → p 2 6 → False :=
  (h 0 4 5 3 2 6 (by decide)).1
theorem c1617 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 4 6 → ¬ p 2 6 → ¬ p 2 3 → ¬ p 3 5 → False :=
  (h 0 4 6 2 3 5 (by decide)).2
theorem c1618 : p 0 5 → p 0 4 → p 4 6 → p 2 6 → p 2 3 → p 3 5 → False :=
  (h 0 4 6 2 3 5 (by decide)).1
theorem c1619 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 4 6 → ¬ p 3 6 → ¬ p 2 3 → ¬ p 2 5 → False :=
  (h 0 4 6 3 2 5 (by decide)).2
theorem c1620 : p 0 5 → p 0 4 → p 4 6 → p 3 6 → p 2 3 → p 2 5 → False :=
  (h 0 4 6 3 2 5 (by decide)).1
theorem c1621 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 2 5 → ¬ p 2 3 → ¬ p 3 4 → ¬ p 4 6 → False :=
  (h 0 5 2 3 4 6 (by decide)).2
theorem c1622 : p 0 6 → p 0 5 → p 2 5 → p 2 3 → p 3 4 → p 4 6 → False :=
  (h 0 5 2 3 4 6 (by decide)).1
theorem c1623 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 2 5 → ¬ p 2 4 → ¬ p 3 4 → ¬ p 3 6 → False :=
  (h 0 5 2 4 3 6 (by decide)).2
theorem c1624 : p 0 6 → p 0 5 → p 2 5 → p 2 4 → p 3 4 → p 3 6 → False :=
  (h 0 5 2 4 3 6 (by decide)).1
theorem c1625 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 3 5 → ¬ p 2 3 → ¬ p 2 4 → ¬ p 4 6 → False :=
  (h 0 5 3 2 4 6 (by decide)).2
theorem c1626 : p 0 6 → p 0 5 → p 3 5 → p 2 3 → p 2 4 → p 4 6 → False :=
  (h 0 5 3 2 4 6 (by decide)).1
theorem c1627 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 3 5 → ¬ p 3 4 → ¬ p 2 4 → ¬ p 2 6 → False :=
  (h 0 5 3 4 2 6 (by decide)).2
theorem c1628 : p 0 6 → p 0 5 → p 3 5 → p 3 4 → p 2 4 → p 2 6 → False :=
  (h 0 5 3 4 2 6 (by decide)).1
theorem c1629 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 4 5 → ¬ p 2 4 → ¬ p 2 3 → ¬ p 3 6 → False :=
  (h 0 5 4 2 3 6 (by decide)).2
theorem c1630 : p 0 6 → p 0 5 → p 4 5 → p 2 4 → p 2 3 → p 3 6 → False :=
  (h 0 5 4 2 3 6 (by decide)).1
theorem c1631 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 4 5 → ¬ p 3 4 → ¬ p 2 3 → ¬ p 2 6 → False :=
  (h 0 5 4 3 2 6 (by decide)).2
theorem c1632 : p 0 6 → p 0 5 → p 4 5 → p 3 4 → p 2 3 → p 2 6 → False :=
  (h 0 5 4 3 2 6 (by decide)).1
theorem c1633 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 3 4 → ¬ p 4 5 → ¬ p 5 7 → False :=
  (h 0 2 3 4 5 7 (by decide)).2
theorem c1634 : p 0 7 → p 0 2 → p 2 3 → p 3 4 → p 4 5 → p 5 7 → False :=
  (h 0 2 3 4 5 7 (by decide)).1
theorem c1635 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 3 4 → ¬ p 4 7 → ¬ p 5 7 → False :=
  (h 0 2 3 4 7 5 (by decide)).2
theorem c1636 : p 0 5 → p 0 2 → p 2 3 → p 3 4 → p 4 7 → p 5 7 → False :=
  (h 0 2 3 4 7 5 (by decide)).1
theorem c1637 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 3 5 → ¬ p 4 5 → ¬ p 4 7 → False :=
  (h 0 2 3 5 4 7 (by decide)).2
theorem c1638 : p 0 7 → p 0 2 → p 2 3 → p 3 5 → p 4 5 → p 4 7 → False :=
  (h 0 2 3 5 4 7 (by decide)).1
theorem c1639 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 3 5 → ¬ p 5 7 → ¬ p 4 7 → False :=
  (h 0 2 3 5 7 4 (by decide)).2
theorem c1640 : p 0 4 → p 0 2 → p 2 3 → p 3 5 → p 5 7 → p 4 7 → False :=
  (h 0 2 3 5 7 4 (by decide)).1
theorem c1641 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 3 7 → ¬ p 4 7 → ¬ p 4 5 → False :=
  (h 0 2 3 7 4 5 (by decide)).2
theorem c1642 : p 0 5 → p 0 2 → p 2 3 → p 3 7 → p 4 7 → p 4 5 → False :=
  (h 0 2 3 7 4 5 (by decide)).1
theorem c1643 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 3 7 → ¬ p 5 7 → ¬ p 4 5 → False :=
  (h 0 2 3 7 5 4 (by decide)).2
theorem c1644 : p 0 4 → p 0 2 → p 2 3 → p 3 7 → p 5 7 → p 4 5 → False :=
  (h 0 2 3 7 5 4 (by decide)).1
theorem c1645 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 3 4 → ¬ p 3 5 → ¬ p 5 7 → False :=
  (h 0 2 4 3 5 7 (by decide)).2
theorem c1646 : p 0 7 → p 0 2 → p 2 4 → p 3 4 → p 3 5 → p 5 7 → False :=
  (h 0 2 4 3 5 7 (by decide)).1
theorem c1647 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 3 4 → ¬ p 3 7 → ¬ p 5 7 → False :=
  (h 0 2 4 3 7 5 (by decide)).2
theorem c1648 : p 0 5 → p 0 2 → p 2 4 → p 3 4 → p 3 7 → p 5 7 → False :=
  (h 0 2 4 3 7 5 (by decide)).1
theorem c1649 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 4 5 → ¬ p 3 5 → ¬ p 3 7 → False :=
  (h 0 2 4 5 3 7 (by decide)).2
theorem c1650 : p 0 7 → p 0 2 → p 2 4 → p 4 5 → p 3 5 → p 3 7 → False :=
  (h 0 2 4 5 3 7 (by decide)).1
theorem c1651 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 4 5 → ¬ p 5 7 → ¬ p 3 7 → False :=
  (h 0 2 4 5 7 3 (by decide)).2
theorem c1652 : p 0 3 → p 0 2 → p 2 4 → p 4 5 → p 5 7 → p 3 7 → False :=
  (h 0 2 4 5 7 3 (by decide)).1
theorem c1653 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 4 7 → ¬ p 3 7 → ¬ p 3 5 → False :=
  (h 0 2 4 7 3 5 (by decide)).2
theorem c1654 : p 0 5 → p 0 2 → p 2 4 → p 4 7 → p 3 7 → p 3 5 → False :=
  (h 0 2 4 7 3 5 (by decide)).1
theorem c1655 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 4 7 → ¬ p 5 7 → ¬ p 3 5 → False :=
  (h 0 2 4 7 5 3 (by decide)).2
theorem c1656 : p 0 3 → p 0 2 → p 2 4 → p 4 7 → p 5 7 → p 3 5 → False :=
  (h 0 2 4 7 5 3 (by decide)).1
theorem c1657 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 3 5 → ¬ p 3 4 → ¬ p 4 7 → False :=
  (h 0 2 5 3 4 7 (by decide)).2
theorem c1658 : p 0 7 → p 0 2 → p 2 5 → p 3 5 → p 3 4 → p 4 7 → False :=
  (h 0 2 5 3 4 7 (by decide)).1
theorem c1659 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 3 5 → ¬ p 3 7 → ¬ p 4 7 → False :=
  (h 0 2 5 3 7 4 (by decide)).2
theorem c1660 : p 0 4 → p 0 2 → p 2 5 → p 3 5 → p 3 7 → p 4 7 → False :=
  (h 0 2 5 3 7 4 (by decide)).1
theorem c1661 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 4 5 → ¬ p 3 4 → ¬ p 3 7 → False :=
  (h 0 2 5 4 3 7 (by decide)).2
theorem c1662 : p 0 7 → p 0 2 → p 2 5 → p 4 5 → p 3 4 → p 3 7 → False :=
  (h 0 2 5 4 3 7 (by decide)).1
theorem c1663 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 4 5 → ¬ p 4 7 → ¬ p 3 7 → False :=
  (h 0 2 5 4 7 3 (by decide)).2
theorem c1664 : p 0 3 → p 0 2 → p 2 5 → p 4 5 → p 4 7 → p 3 7 → False :=
  (h 0 2 5 4 7 3 (by decide)).1
theorem c1665 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 5 7 → ¬ p 3 7 → ¬ p 3 4 → False :=
  (h 0 2 5 7 3 4 (by decide)).2
theorem c1666 : p 0 4 → p 0 2 → p 2 5 → p 5 7 → p 3 7 → p 3 4 → False :=
  (h 0 2 5 7 3 4 (by decide)).1
theorem c1667 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 5 7 → ¬ p 4 7 → ¬ p 3 4 → False :=
  (h 0 2 5 7 4 3 (by decide)).2
theorem c1668 : p 0 3 → p 0 2 → p 2 5 → p 5 7 → p 4 7 → p 3 4 → False :=
  (h 0 2 5 7 4 3 (by decide)).1
theorem c1669 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 3 7 → ¬ p 3 4 → ¬ p 4 5 → False :=
  (h 0 2 7 3 4 5 (by decide)).2
theorem c1670 : p 0 5 → p 0 2 → p 2 7 → p 3 7 → p 3 4 → p 4 5 → False :=
  (h 0 2 7 3 4 5 (by decide)).1
theorem c1671 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 3 7 → ¬ p 3 5 → ¬ p 4 5 → False :=
  (h 0 2 7 3 5 4 (by decide)).2
theorem c1672 : p 0 4 → p 0 2 → p 2 7 → p 3 7 → p 3 5 → p 4 5 → False :=
  (h 0 2 7 3 5 4 (by decide)).1
theorem c1673 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 4 7 → ¬ p 3 4 → ¬ p 3 5 → False :=
  (h 0 2 7 4 3 5 (by decide)).2
theorem c1674 : p 0 5 → p 0 2 → p 2 7 → p 4 7 → p 3 4 → p 3 5 → False :=
  (h 0 2 7 4 3 5 (by decide)).1
theorem c1675 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 4 7 → ¬ p 4 5 → ¬ p 3 5 → False :=
  (h 0 2 7 4 5 3 (by decide)).2
theorem c1676 : p 0 3 → p 0 2 → p 2 7 → p 4 7 → p 4 5 → p 3 5 → False :=
  (h 0 2 7 4 5 3 (by decide)).1
theorem c1677 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 5 7 → ¬ p 3 5 → ¬ p 3 4 → False :=
  (h 0 2 7 5 3 4 (by decide)).2
theorem c1678 : p 0 4 → p 0 2 → p 2 7 → p 5 7 → p 3 5 → p 3 4 → False :=
  (h 0 2 7 5 3 4 (by decide)).1
theorem c1679 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 5 7 → ¬ p 4 5 → ¬ p 3 4 → False :=
  (h 0 2 7 5 4 3 (by decide)).2
theorem c1680 : p 0 3 → p 0 2 → p 2 7 → p 5 7 → p 4 5 → p 3 4 → False :=
  (h 0 2 7 5 4 3 (by decide)).1
theorem c1681 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 2 4 → ¬ p 4 5 → ¬ p 5 7 → False :=
  (h 0 3 2 4 5 7 (by decide)).2
theorem c1682 : p 0 7 → p 0 3 → p 2 3 → p 2 4 → p 4 5 → p 5 7 → False :=
  (h 0 3 2 4 5 7 (by decide)).1
theorem c1683 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 2 4 → ¬ p 4 7 → ¬ p 5 7 → False :=
  (h 0 3 2 4 7 5 (by decide)).2
theorem c1684 : p 0 5 → p 0 3 → p 2 3 → p 2 4 → p 4 7 → p 5 7 → False :=
  (h 0 3 2 4 7 5 (by decide)).1
theorem c1685 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 2 5 → ¬ p 4 5 → ¬ p 4 7 → False :=
  (h 0 3 2 5 4 7 (by decide)).2
theorem c1686 : p 0 7 → p 0 3 → p 2 3 → p 2 5 → p 4 5 → p 4 7 → False :=
  (h 0 3 2 5 4 7 (by decide)).1
theorem c1687 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 2 5 → ¬ p 5 7 → ¬ p 4 7 → False :=
  (h 0 3 2 5 7 4 (by decide)).2
theorem c1688 : p 0 4 → p 0 3 → p 2 3 → p 2 5 → p 5 7 → p 4 7 → False :=
  (h 0 3 2 5 7 4 (by decide)).1
theorem c1689 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 2 7 → ¬ p 4 7 → ¬ p 4 5 → False :=
  (h 0 3 2 7 4 5 (by decide)).2
theorem c1690 : p 0 5 → p 0 3 → p 2 3 → p 2 7 → p 4 7 → p 4 5 → False :=
  (h 0 3 2 7 4 5 (by decide)).1
theorem c1691 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 2 7 → ¬ p 5 7 → ¬ p 4 5 → False :=
  (h 0 3 2 7 5 4 (by decide)).2
theorem c1692 : p 0 4 → p 0 3 → p 2 3 → p 2 7 → p 5 7 → p 4 5 → False :=
  (h 0 3 2 7 5 4 (by decide)).1
theorem c1693 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 3 4 → ¬ p 2 4 → ¬ p 2 5 → ¬ p 5 7 → False :=
  (h 0 3 4 2 5 7 (by decide)).2
theorem c1694 : p 0 7 → p 0 3 → p 3 4 → p 2 4 → p 2 5 → p 5 7 → False :=
  (h 0 3 4 2 5 7 (by decide)).1
theorem c1695 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 3 4 → ¬ p 2 4 → ¬ p 2 7 → ¬ p 5 7 → False :=
  (h 0 3 4 2 7 5 (by decide)).2
theorem c1696 : p 0 5 → p 0 3 → p 3 4 → p 2 4 → p 2 7 → p 5 7 → False :=
  (h 0 3 4 2 7 5 (by decide)).1
theorem c1697 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 3 4 → ¬ p 4 5 → ¬ p 2 5 → ¬ p 2 7 → False :=
  (h 0 3 4 5 2 7 (by decide)).2
theorem c1698 : p 0 7 → p 0 3 → p 3 4 → p 4 5 → p 2 5 → p 2 7 → False :=
  (h 0 3 4 5 2 7 (by decide)).1
theorem c1699 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 3 4 → ¬ p 4 7 → ¬ p 2 7 → ¬ p 2 5 → False :=
  (h 0 3 4 7 2 5 (by decide)).2
theorem c1700 : p 0 5 → p 0 3 → p 3 4 → p 4 7 → p 2 7 → p 2 5 → False :=
  (h 0 3 4 7 2 5 (by decide)).1
theorem c1701 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 3 5 → ¬ p 2 5 → ¬ p 2 4 → ¬ p 4 7 → False :=
  (h 0 3 5 2 4 7 (by decide)).2
theorem c1702 : p 0 7 → p 0 3 → p 3 5 → p 2 5 → p 2 4 → p 4 7 → False :=
  (h 0 3 5 2 4 7 (by decide)).1
theorem c1703 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 3 5 → ¬ p 2 5 → ¬ p 2 7 → ¬ p 4 7 → False :=
  (h 0 3 5 2 7 4 (by decide)).2
theorem c1704 : p 0 4 → p 0 3 → p 3 5 → p 2 5 → p 2 7 → p 4 7 → False :=
  (h 0 3 5 2 7 4 (by decide)).1
theorem c1705 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 3 5 → ¬ p 4 5 → ¬ p 2 4 → ¬ p 2 7 → False :=
  (h 0 3 5 4 2 7 (by decide)).2
theorem c1706 : p 0 7 → p 0 3 → p 3 5 → p 4 5 → p 2 4 → p 2 7 → False :=
  (h 0 3 5 4 2 7 (by decide)).1
theorem c1707 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 3 5 → ¬ p 5 7 → ¬ p 2 7 → ¬ p 2 4 → False :=
  (h 0 3 5 7 2 4 (by decide)).2
theorem c1708 : p 0 4 → p 0 3 → p 3 5 → p 5 7 → p 2 7 → p 2 4 → False :=
  (h 0 3 5 7 2 4 (by decide)).1
theorem c1709 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 3 7 → ¬ p 2 7 → ¬ p 2 4 → ¬ p 4 5 → False :=
  (h 0 3 7 2 4 5 (by decide)).2
theorem c1710 : p 0 5 → p 0 3 → p 3 7 → p 2 7 → p 2 4 → p 4 5 → False :=
  (h 0 3 7 2 4 5 (by decide)).1
theorem c1711 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 3 7 → ¬ p 2 7 → ¬ p 2 5 → ¬ p 4 5 → False :=
  (h 0 3 7 2 5 4 (by decide)).2
theorem c1712 : p 0 4 → p 0 3 → p 3 7 → p 2 7 → p 2 5 → p 4 5 → False :=
  (h 0 3 7 2 5 4 (by decide)).1
theorem c1713 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 3 7 → ¬ p 4 7 → ¬ p 2 4 → ¬ p 2 5 → False :=
  (h 0 3 7 4 2 5 (by decide)).2
theorem c1714 : p 0 5 → p 0 3 → p 3 7 → p 4 7 → p 2 4 → p 2 5 → False :=
  (h 0 3 7 4 2 5 (by decide)).1
theorem c1715 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 3 7 → ¬ p 5 7 → ¬ p 2 5 → ¬ p 2 4 → False :=
  (h 0 3 7 5 2 4 (by decide)).2
theorem c1716 : p 0 4 → p 0 3 → p 3 7 → p 5 7 → p 2 5 → p 2 4 → False :=
  (h 0 3 7 5 2 4 (by decide)).1
theorem c1717 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 2 4 → ¬ p 2 3 → ¬ p 3 5 → ¬ p 5 7 → False :=
  (h 0 4 2 3 5 7 (by decide)).2
theorem c1718 : p 0 7 → p 0 4 → p 2 4 → p 2 3 → p 3 5 → p 5 7 → False :=
  (h 0 4 2 3 5 7 (by decide)).1
theorem c1719 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 2 4 → ¬ p 2 3 → ¬ p 3 7 → ¬ p 5 7 → False :=
  (h 0 4 2 3 7 5 (by decide)).2
theorem c1720 : p 0 5 → p 0 4 → p 2 4 → p 2 3 → p 3 7 → p 5 7 → False :=
  (h 0 4 2 3 7 5 (by decide)).1
theorem c1721 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 2 4 → ¬ p 2 5 → ¬ p 3 5 → ¬ p 3 7 → False :=
  (h 0 4 2 5 3 7 (by decide)).2
theorem c1722 : p 0 7 → p 0 4 → p 2 4 → p 2 5 → p 3 5 → p 3 7 → False :=
  (h 0 4 2 5 3 7 (by decide)).1
theorem c1723 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 2 4 → ¬ p 2 7 → ¬ p 3 7 → ¬ p 3 5 → False :=
  (h 0 4 2 7 3 5 (by decide)).2
theorem c1724 : p 0 5 → p 0 4 → p 2 4 → p 2 7 → p 3 7 → p 3 5 → False :=
  (h 0 4 2 7 3 5 (by decide)).1
theorem c1725 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 3 4 → ¬ p 2 3 → ¬ p 2 5 → ¬ p 5 7 → False :=
  (h 0 4 3 2 5 7 (by decide)).2
theorem c1726 : p 0 7 → p 0 4 → p 3 4 → p 2 3 → p 2 5 → p 5 7 → False :=
  (h 0 4 3 2 5 7 (by decide)).1
theorem c1727 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 3 4 → ¬ p 2 3 → ¬ p 2 7 → ¬ p 5 7 → False :=
  (h 0 4 3 2 7 5 (by decide)).2
theorem c1728 : p 0 5 → p 0 4 → p 3 4 → p 2 3 → p 2 7 → p 5 7 → False :=
  (h 0 4 3 2 7 5 (by decide)).1
theorem c1729 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 3 4 → ¬ p 3 5 → ¬ p 2 5 → ¬ p 2 7 → False :=
  (h 0 4 3 5 2 7 (by decide)).2
theorem c1730 : p 0 7 → p 0 4 → p 3 4 → p 3 5 → p 2 5 → p 2 7 → False :=
  (h 0 4 3 5 2 7 (by decide)).1
theorem c1731 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 3 4 → ¬ p 3 7 → ¬ p 2 7 → ¬ p 2 5 → False :=
  (h 0 4 3 7 2 5 (by decide)).2
theorem c1732 : p 0 5 → p 0 4 → p 3 4 → p 3 7 → p 2 7 → p 2 5 → False :=
  (h 0 4 3 7 2 5 (by decide)).1
theorem c1733 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 4 5 → ¬ p 2 5 → ¬ p 2 3 → ¬ p 3 7 → False :=
  (h 0 4 5 2 3 7 (by decide)).2
theorem c1734 : p 0 7 → p 0 4 → p 4 5 → p 2 5 → p 2 3 → p 3 7 → False :=
  (h 0 4 5 2 3 7 (by decide)).1
theorem c1735 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 4 5 → ¬ p 3 5 → ¬ p 2 3 → ¬ p 2 7 → False :=
  (h 0 4 5 3 2 7 (by decide)).2
theorem c1736 : p 0 7 → p 0 4 → p 4 5 → p 3 5 → p 2 3 → p 2 7 → False :=
  (h 0 4 5 3 2 7 (by decide)).1
theorem c1737 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 4 7 → ¬ p 2 7 → ¬ p 2 3 → ¬ p 3 5 → False :=
  (h 0 4 7 2 3 5 (by decide)).2
theorem c1738 : p 0 5 → p 0 4 → p 4 7 → p 2 7 → p 2 3 → p 3 5 → False :=
  (h 0 4 7 2 3 5 (by decide)).1
theorem c1739 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 4 7 → ¬ p 3 7 → ¬ p 2 3 → ¬ p 2 5 → False :=
  (h 0 4 7 3 2 5 (by decide)).2
theorem c1740 : p 0 5 → p 0 4 → p 4 7 → p 3 7 → p 2 3 → p 2 5 → False :=
  (h 0 4 7 3 2 5 (by decide)).1
theorem c1741 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 2 5 → ¬ p 2 3 → ¬ p 3 4 → ¬ p 4 7 → False :=
  (h 0 5 2 3 4 7 (by decide)).2
theorem c1742 : p 0 7 → p 0 5 → p 2 5 → p 2 3 → p 3 4 → p 4 7 → False :=
  (h 0 5 2 3 4 7 (by decide)).1
theorem c1743 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 2 5 → ¬ p 2 4 → ¬ p 3 4 → ¬ p 3 7 → False :=
  (h 0 5 2 4 3 7 (by decide)).2
theorem c1744 : p 0 7 → p 0 5 → p 2 5 → p 2 4 → p 3 4 → p 3 7 → False :=
  (h 0 5 2 4 3 7 (by decide)).1
theorem c1745 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 3 5 → ¬ p 2 3 → ¬ p 2 4 → ¬ p 4 7 → False :=
  (h 0 5 3 2 4 7 (by decide)).2
theorem c1746 : p 0 7 → p 0 5 → p 3 5 → p 2 3 → p 2 4 → p 4 7 → False :=
  (h 0 5 3 2 4 7 (by decide)).1
theorem c1747 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 3 5 → ¬ p 3 4 → ¬ p 2 4 → ¬ p 2 7 → False :=
  (h 0 5 3 4 2 7 (by decide)).2
theorem c1748 : p 0 7 → p 0 5 → p 3 5 → p 3 4 → p 2 4 → p 2 7 → False :=
  (h 0 5 3 4 2 7 (by decide)).1
theorem c1749 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 4 5 → ¬ p 2 4 → ¬ p 2 3 → ¬ p 3 7 → False :=
  (h 0 5 4 2 3 7 (by decide)).2
theorem c1750 : p 0 7 → p 0 5 → p 4 5 → p 2 4 → p 2 3 → p 3 7 → False :=
  (h 0 5 4 2 3 7 (by decide)).1
theorem c1751 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 4 5 → ¬ p 3 4 → ¬ p 2 3 → ¬ p 2 7 → False :=
  (h 0 5 4 3 2 7 (by decide)).2
theorem c1752 : p 0 7 → p 0 5 → p 4 5 → p 3 4 → p 2 3 → p 2 7 → False :=
  (h 0 5 4 3 2 7 (by decide)).1
theorem c1753 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 3 6 → ¬ p 4 6 → ¬ p 4 7 → False :=
  (h 0 2 3 6 4 7 (by decide)).2
theorem c1754 : p 0 7 → p 0 2 → p 2 3 → p 3 6 → p 4 6 → p 4 7 → False :=
  (h 0 2 3 6 4 7 (by decide)).1
theorem c1755 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 3 7 → ¬ p 4 7 → ¬ p 4 6 → False :=
  (h 0 2 3 7 4 6 (by decide)).2
theorem c1756 : p 0 6 → p 0 2 → p 2 3 → p 3 7 → p 4 7 → p 4 6 → False :=
  (h 0 2 3 7 4 6 (by decide)).1
theorem c1757 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 4 6 → ¬ p 3 6 → ¬ p 3 7 → False :=
  (h 0 2 4 6 3 7 (by decide)).2
theorem c1758 : p 0 7 → p 0 2 → p 2 4 → p 4 6 → p 3 6 → p 3 7 → False :=
  (h 0 2 4 6 3 7 (by decide)).1
theorem c1759 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 4 7 → ¬ p 3 7 → ¬ p 3 6 → False :=
  (h 0 2 4 7 3 6 (by decide)).2
theorem c1760 : p 0 6 → p 0 2 → p 2 4 → p 4 7 → p 3 7 → p 3 6 → False :=
  (h 0 2 4 7 3 6 (by decide)).1
theorem c1761 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 3 6 → ¬ p 3 4 → ¬ p 4 7 → False :=
  (h 0 2 6 3 4 7 (by decide)).2
theorem c1762 : p 0 7 → p 0 2 → p 2 6 → p 3 6 → p 3 4 → p 4 7 → False :=
  (h 0 2 6 3 4 7 (by decide)).1
theorem c1763 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 3 6 → ¬ p 3 7 → ¬ p 4 7 → False :=
  (h 0 2 6 3 7 4 (by decide)).2
theorem c1764 : p 0 4 → p 0 2 → p 2 6 → p 3 6 → p 3 7 → p 4 7 → False :=
  (h 0 2 6 3 7 4 (by decide)).1
theorem c1765 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 4 6 → ¬ p 3 4 → ¬ p 3 7 → False :=
  (h 0 2 6 4 3 7 (by decide)).2
theorem c1766 : p 0 7 → p 0 2 → p 2 6 → p 4 6 → p 3 4 → p 3 7 → False :=
  (h 0 2 6 4 3 7 (by decide)).1
theorem c1767 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 4 6 → ¬ p 4 7 → ¬ p 3 7 → False :=
  (h 0 2 6 4 7 3 (by decide)).2
theorem c1768 : p 0 3 → p 0 2 → p 2 6 → p 4 6 → p 4 7 → p 3 7 → False :=
  (h 0 2 6 4 7 3 (by decide)).1
theorem c1769 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 3 7 → ¬ p 3 4 → ¬ p 4 6 → False :=
  (h 0 2 7 3 4 6 (by decide)).2
theorem c1770 : p 0 6 → p 0 2 → p 2 7 → p 3 7 → p 3 4 → p 4 6 → False :=
  (h 0 2 7 3 4 6 (by decide)).1
theorem c1771 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 3 7 → ¬ p 3 6 → ¬ p 4 6 → False :=
  (h 0 2 7 3 6 4 (by decide)).2
theorem c1772 : p 0 4 → p 0 2 → p 2 7 → p 3 7 → p 3 6 → p 4 6 → False :=
  (h 0 2 7 3 6 4 (by decide)).1
theorem c1773 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 4 7 → ¬ p 3 4 → ¬ p 3 6 → False :=
  (h 0 2 7 4 3 6 (by decide)).2
theorem c1774 : p 0 6 → p 0 2 → p 2 7 → p 4 7 → p 3 4 → p 3 6 → False :=
  (h 0 2 7 4 3 6 (by decide)).1
theorem c1775 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 4 7 → ¬ p 4 6 → ¬ p 3 6 → False :=
  (h 0 2 7 4 6 3 (by decide)).2
theorem c1776 : p 0 3 → p 0 2 → p 2 7 → p 4 7 → p 4 6 → p 3 6 → False :=
  (h 0 2 7 4 6 3 (by decide)).1
theorem c1777 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 2 6 → ¬ p 4 6 → ¬ p 4 7 → False :=
  (h 0 3 2 6 4 7 (by decide)).2
theorem c1778 : p 0 7 → p 0 3 → p 2 3 → p 2 6 → p 4 6 → p 4 7 → False :=
  (h 0 3 2 6 4 7 (by decide)).1
theorem c1779 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 2 7 → ¬ p 4 7 → ¬ p 4 6 → False :=
  (h 0 3 2 7 4 6 (by decide)).2
theorem c1780 : p 0 6 → p 0 3 → p 2 3 → p 2 7 → p 4 7 → p 4 6 → False :=
  (h 0 3 2 7 4 6 (by decide)).1
theorem c1781 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 3 4 → ¬ p 4 6 → ¬ p 2 6 → ¬ p 2 7 → False :=
  (h 0 3 4 6 2 7 (by decide)).2
theorem c1782 : p 0 7 → p 0 3 → p 3 4 → p 4 6 → p 2 6 → p 2 7 → False :=
  (h 0 3 4 6 2 7 (by decide)).1
theorem c1783 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 3 4 → ¬ p 4 7 → ¬ p 2 7 → ¬ p 2 6 → False :=
  (h 0 3 4 7 2 6 (by decide)).2
theorem c1784 : p 0 6 → p 0 3 → p 3 4 → p 4 7 → p 2 7 → p 2 6 → False :=
  (h 0 3 4 7 2 6 (by decide)).1
theorem c1785 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 3 6 → ¬ p 2 6 → ¬ p 2 4 → ¬ p 4 7 → False :=
  (h 0 3 6 2 4 7 (by decide)).2
theorem c1786 : p 0 7 → p 0 3 → p 3 6 → p 2 6 → p 2 4 → p 4 7 → False :=
  (h 0 3 6 2 4 7 (by decide)).1
theorem c1787 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 3 6 → ¬ p 2 6 → ¬ p 2 7 → ¬ p 4 7 → False :=
  (h 0 3 6 2 7 4 (by decide)).2
theorem c1788 : p 0 4 → p 0 3 → p 3 6 → p 2 6 → p 2 7 → p 4 7 → False :=
  (h 0 3 6 2 7 4 (by decide)).1
theorem c1789 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 3 6 → ¬ p 4 6 → ¬ p 2 4 → ¬ p 2 7 → False :=
  (h 0 3 6 4 2 7 (by decide)).2
theorem c1790 : p 0 7 → p 0 3 → p 3 6 → p 4 6 → p 2 4 → p 2 7 → False :=
  (h 0 3 6 4 2 7 (by decide)).1
theorem c1791 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 3 7 → ¬ p 2 7 → ¬ p 2 4 → ¬ p 4 6 → False :=
  (h 0 3 7 2 4 6 (by decide)).2
theorem c1792 : p 0 6 → p 0 3 → p 3 7 → p 2 7 → p 2 4 → p 4 6 → False :=
  (h 0 3 7 2 4 6 (by decide)).1
theorem c1793 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 3 7 → ¬ p 2 7 → ¬ p 2 6 → ¬ p 4 6 → False :=
  (h 0 3 7 2 6 4 (by decide)).2
theorem c1794 : p 0 4 → p 0 3 → p 3 7 → p 2 7 → p 2 6 → p 4 6 → False :=
  (h 0 3 7 2 6 4 (by decide)).1
theorem c1795 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 3 7 → ¬ p 4 7 → ¬ p 2 4 → ¬ p 2 6 → False :=
  (h 0 3 7 4 2 6 (by decide)).2
theorem c1796 : p 0 6 → p 0 3 → p 3 7 → p 4 7 → p 2 4 → p 2 6 → False :=
  (h 0 3 7 4 2 6 (by decide)).1
theorem c1797 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 2 4 → ¬ p 2 6 → ¬ p 3 6 → ¬ p 3 7 → False :=
  (h 0 4 2 6 3 7 (by decide)).2
theorem c1798 : p 0 7 → p 0 4 → p 2 4 → p 2 6 → p 3 6 → p 3 7 → False :=
  (h 0 4 2 6 3 7 (by decide)).1
theorem c1799 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 2 4 → ¬ p 2 7 → ¬ p 3 7 → ¬ p 3 6 → False :=
  (h 0 4 2 7 3 6 (by decide)).2
theorem c1800 : p 0 6 → p 0 4 → p 2 4 → p 2 7 → p 3 7 → p 3 6 → False :=
  (h 0 4 2 7 3 6 (by decide)).1
theorem c1801 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 3 4 → ¬ p 3 6 → ¬ p 2 6 → ¬ p 2 7 → False :=
  (h 0 4 3 6 2 7 (by decide)).2
theorem c1802 : p 0 7 → p 0 4 → p 3 4 → p 3 6 → p 2 6 → p 2 7 → False :=
  (h 0 4 3 6 2 7 (by decide)).1
theorem c1803 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 3 4 → ¬ p 3 7 → ¬ p 2 7 → ¬ p 2 6 → False :=
  (h 0 4 3 7 2 6 (by decide)).2
theorem c1804 : p 0 6 → p 0 4 → p 3 4 → p 3 7 → p 2 7 → p 2 6 → False :=
  (h 0 4 3 7 2 6 (by decide)).1
theorem c1805 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 4 6 → ¬ p 2 6 → ¬ p 2 3 → ¬ p 3 7 → False :=
  (h 0 4 6 2 3 7 (by decide)).2
end A5.SixCert
