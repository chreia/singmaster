module

public import Pascal.Products.RectangleHeight

/-!
# Sizes of the ordinary alphabets and Taylor sums

Every alphabet of the ordinary rectangle, including the full degree
box, fits in H bits. The entries of a word use at most H further bits
per position for all Taylor sums combined.
-/

@[expose] public section

namespace Singmaster.Products

open Rectangle

variable {t n n' m m' r e L k u J C D M N x y H K R a : ℕ}

theorem pow_le_two_pow {d : ℕ} (h : expThreshold d ≤ H) (ha : a ≤ d) :
    H^a ≤ 2^H :=
  (Nat.pow_le_pow_left (Nat.le_succ H) _).trans
    ((Nat.pow_le_pow_right (Nat.succ_pos _) ha).trans (pow_succ_le_two_pow h))

theorem samplePrimes_card (hb : 24 ≤ bits t) :
    (samplePrimes t).card ≤ bits t ^ 6 := by
  have hs : samplePrimes t ⊆ Finset.Icc 1 (bits t ^ 6) := by
    intro p hp
    obtain ⟨hprime,_,hhi,_⟩ := mem_samplePrimes hb hp
    exact Finset.mem_Icc.mpr ⟨hprime.pos,hhi⟩
  simpa using Finset.card_le_card hs

theorem taylorCost_le (hJ : J+1 ≤ H) (ht : expThreshold 84 ≤ H) :
    taylorCost J ≤ 2^H := by
  apply (Nat.pow_le_pow_left ((jet_card_upper _).trans (Nat.pow_le_pow_left hJ _)) 3).trans
  rw [← Nat.pow_mul]
  exact pow_le_two_pow ht (by decide)

theorem taylorCost_charged (h₀ : 0 < t) (hb : 1 < bits t)
    (hJ : J+1 ≤ dataHeight t) (ht : expThreshold 84 ≤ dataHeight t)
    (hm : 400*(m+1) ≤ dataHeight t) :
    Charged t (dataHeight t) ((taylorCost J)^(m+1)) := by
  apply Charged.of_binary h₀ hb
  apply linear_bit_cost hm
  rw [Nat.mul_comm, Nat.pow_mul]
  exact Nat.pow_le_pow_left (taylorCost_le hJ ht) _

structure AlphabetSizes (x y M N e L u J C D H : ℕ) : Prop where
  label : Fintype.card (Label x y) ≤ 2^H
  jet : Fintype.card (Jet J) ≤ 2^H
  tag : Fintype.card (Tag x y J) ≤ 2^H
  base : Fintype.card (BaseRow x y J) ≤ 2^H
  probe : Nat.card (Probe M N e L u C D) ≤ 2^H
  box : (∏ j, (1 + 4*(sides M N e j*((D+C+2)*(L*u))))) ≤ 2^H
  taylor : taylorCost J ≤ 2^H

theorem AlphabetSizes.probe_card (h : AlphabetSizes x y M N e L u J C D H)
    [Fintype (Probe M N e L u C D)] : Fintype.card (Probe M N e L u C D) ≤ 2^H :=
  (Nat.card_eq_fintype_card.symm.le).trans h.probe

theorem OrdinaryShape.sizes (s : OrdinaryShape x y M N e L k u J C D K)
    (hx : x ≤ H) (hy : y ≤ H) (hJ : J+1 ≤ H) (hK : K ≤ H)
    (ht : expThreshold 84 ≤ H) : AlphabetSizes x y M N e L u J C D H := by
  have hL : Nat.card (Label x y) ≤ H^2 := by
    rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, sq]
    exact Nat.mul_le_mul hx hy
  have hB : Nat.card (BaseRow x y J) ≤ H^6 := by
    apply (row_card_upper x y J).trans
    exact (Nat.mul_le_mul (Nat.mul_le_mul hx hy) (Nat.pow_le_pow_left hJ 4)).trans_eq
      (by ring)
  have hT : Nat.card (Tag x y J) ≤ H^6 := (row_card_lower x y J).trans hB
  have hc : K * Nat.card (Tag x y J) ≤ 2^H :=
    (Nat.mul_le_mul hK hT).trans ((le_of_eq (pow_succ' H 6).symm).trans
      (pow_le_two_pow ht (by decide)))
  have hjet := (jet_card_upper J).trans (Nat.pow_le_pow_left hJ 4)
  refine ⟨?_,?_,?_,?_,s.shape.2.1.trans hc,s.shape.2.2.trans hc,taylorCost_le hJ ht⟩
  all_goals rw [← Nat.card_eq_fintype_card]
  · exact hL.trans (pow_le_two_pow ht (by decide))
  · exact hjet.trans (pow_le_two_pow ht (by decide))
  · exact hT.trans (pow_le_two_pow ht (by decide))
  · exact hB.trans (pow_le_two_pow ht (by decide))

theorem label_le_bits (h : Left t n m) (r : ℕ) : m/r+1 ≤ bits t :=
  Nat.succ_le_succ ((Nat.div_le_self _ _).trans h.index_le_log2)

theorem label_le_height (h : Left t n m) (r : ℕ) : m/r+1 ≤ dataHeight t :=
  (label_le_bits h r).trans (bits_le_height _)

end Singmaster.Products
