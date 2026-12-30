module

public import Pascal.Transport.Mask
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

/-!
# Integer boxes and boundary strips for signed translations
-/

@[expose] public section

namespace Singmaster.Transport

open Finset Mask

def triple : ℤ × ℤ × ℤ ↪ Mask where
  toFun t := ⟨t.1, t.2.1, t.2.2⟩
  inj' := by rintro ⟨x,y,z⟩ ⟨u,v,w⟩ h; simpa using h

/-- Remove d entries at each horizontal end and e at each central end. -/
def inner (m d e : ℕ) : Finset Mask :=
  let A := Ico (d : ℤ) ((m : ℤ) - d)
  let C := Ico (e : ℤ) (((m*m : ℕ) : ℤ) - e)
  (A ×ˢ A ×ˢ C).map triple

def box (m : ℕ) : Finset Mask := inner m 0 0

abbrev Symbol (m : ℕ) := ↥(box m)

variable {m d e : ℕ} {g h : Mask}

theorem mem_inner : g ∈ inner m d e ↔
    ((d : ℤ) ≤ g.x ∧ g.x < (m : ℤ) - d) ∧
    ((d : ℤ) ≤ g.y ∧ g.y < (m : ℤ) - d) ∧
    ((e : ℤ) ≤ g.z ∧ g.z < ((m*m : ℕ) : ℤ) - e) := by
  constructor
  · intro hg
    obtain ⟨⟨x,y,z⟩,hx,rfl⟩ := mem_map.mp hg
    simpa only [mem_product, mem_Ico] using! hx
  · intro hg
    refine mem_map.mpr ⟨(g.x,g.y,g.z), ?_, rfl⟩
    simpa only [mem_product, mem_Ico] using hg

theorem mem_box : g ∈ box m ↔
    (0 ≤ g.x ∧ g.x < (m : ℤ)) ∧ (0 ≤ g.y ∧ g.y < (m : ℤ)) ∧
    (0 ≤ g.z ∧ g.z < ((m*m : ℕ) : ℤ)) := by
  simp only [box, mem_inner, Nat.cast_zero, sub_zero]

theorem inner_subset : inner m d e ⊆ box m := by
  intro g hg
  rw [mem_inner] at hg
  rw [mem_box]
  omega

theorem bounded_of_mem_box (hg : g ∈ box m) : Bounded m g := by
  rw [mem_box] at hg
  unfold Bounded Fits
  omega

theorem card_inner (m d e : ℕ) :
    (inner m d e).card = (m-2*d)*((m-2*d)*(m*m-2*e)) := by
  have eq (n r : ℕ) : (((n : ℤ) - r) - r).toNat = n-2*r := by omega
  simp only [inner, card_map, card_product, Int.card_Ico, eq]

@[simp] theorem card_box (m : ℕ) : (box m).card = m^4 := by
  rw [box, card_inner]
  simp
  ring

@[simp] theorem card_symbol (m : ℕ) : Fintype.card (Symbol m) = m^4 := by
  rw [Fintype.card_coe, card_box]

theorem card_boundary (m d e : ℕ) :
    (box m \ inner m d e).card ≤ 4*d*m^3 + 2*e*m^2 := by
  rw [card_sdiff_of_subset inner_subset, card_box, card_inner]
  let a := m - 2*d
  let b := m*m - 2*e
  have ha : a ≤ m := Nat.sub_le _ _
  have h₁ : m^4 ≤ (a+2*d)*m^3 := by
    rw [show m^4 = m*m^3 by ring]
    exact Nat.mul_le_mul_right _ (by unfold a; omega)
  have h₂ : a*m^3 ≤ a*((a+2*d)*(m*m)) :=
    Nat.mul_le_mul_left _ (by rw [show m^3 = m*(m*m) by ring]
                              exact Nat.mul_le_mul_right _ (by unfold a; omega))
  have h₃ : a*(a*(m*m)) ≤ a*(a*(b+2*e)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by unfold b; omega))
  have h₄ : a*(2*d*(m*m)) ≤ 2*d*m^3 := by
    rw [show 2*d*m^3 = m*(2*d*(m*m)) by ring]
    exact Nat.mul_le_mul_right _ ha
  have h₅ : a*(a*(2*e)) ≤ 2*e*m^2 := by
    rw [← Nat.mul_assoc, Nat.mul_comm _ (2*e), pow_two]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul ha ha)
  rw [Nat.add_mul] at h₁
  rw [Nat.add_mul, Nat.mul_add] at h₂
  rw [Nat.mul_add, Nat.mul_add] at h₃
  rw [show 4*d*m^3 = 2*d*m^3+2*d*m^3 by ring]
  change m^4 - a*(a*b) ≤ _
  omega

/-- Both left and right multiplication preserve the inner rectangle
as a subset of the original box. -/
theorem mul_mem_box (hg : g ∈ inner m d (e+d*m)) (hh : Fits d e h) :
    g*h ∈ box m ∧ h*g ∈ box m := by
  have hb := bounded_of_mem_box (inner_subset hg)
  have hxy : (g.x*h.y).natAbs ≤ d*m := by
    rw [Int.natAbs_mul, Nat.mul_comm d m]
    exact Nat.mul_le_mul hb.1 hh.2.1
  have hyx : (h.x*g.y).natAbs ≤ d*m := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hh.1 hb.2.1
  rw [mem_inner] at hg
  unfold Fits at hh
  rw [mem_box, mem_box, mul_x, mul_x, mul_y, mul_y, mul_z, mul_z]
  omega

def edgeLoss (m d e : ℕ) := 6*d*m^3 + 2*e*m^2

theorem card_edge (m d e : ℕ) :
    (box m \ inner m d (e+d*m)).card ≤ edgeLoss m d e := by
  apply (card_boundary _ _ _).trans
  unfold edgeLoss
  exact le_of_eq (by ring)

theorem edgeLoss_radius (h : d ≤ m) : edgeLoss m d (d*d) ≤ 8*d*m^3 := by
  rw [edgeLoss, show 8*d*m^3 = 6*d*m^3 + 2*(d*m)*m^2 by ring]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ h))) _

end Singmaster.Transport
