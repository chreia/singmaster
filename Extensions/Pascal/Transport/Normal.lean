module

public import Pascal.Transport.PairedExpansion

/-!
# Uniform error fractions and binary height exponents
-/

@[expose] public section

noncomputable section

namespace Singmaster.Transport

variable {u v J ν m M a ℓ k E C R B : ℕ}

theorem edgeLoss_fraction (hu : u*J ≤ m) (ha : u*J*a ≤ R*m^2) :
    u*edgeLoss m J (a*J) ≤ (6+2*R)*m^4 := by
  calc
    _ = 6*(u*J)*m^3 + 2*(u*J*a)*m^2 := by unfold edgeLoss; ring
    _ ≤ 6*m*m^3 + 2*(R*m^2)*m^2 := by gcongr
    _ = _ := by ring

theorem move_fraction (hu : u*J ≤ m) (ha : u*J*a ≤ R*m^2) (hE : u*E ≤ C*(J*ν*k)) :
    u*moveError J ν m a k E ≤ (C+12+4*R)*(J*ν*m^4*k) := by
  calc
    _ = 2*(J*ν*(u*edgeLoss m J (a*J))*k) + m^4*(u*E) := by unfold moveError; ring
    _ ≤ 2*(J*ν*((6+2*R)*m^4)*k) + m^4*(C*(J*ν*k)) := by
      have := edgeLoss_fraction hu ha
      gcongr
    _ = _ := by ring

theorem repair_fraction (hu : u*J ≤ m)
    (ha : u*J*(a+6*Word.repairRadius ℓ a) ≤ m^2) (hE : u*E ≤ C*(J*ν*k)) :
    u*repairError J ν m ℓ a k E ≤
      (6*C+96)*(Fintype.card (Alphabet J ν m)*k) := by
  have h := move_fraction hu (ha.trans_eq (one_mul _).symm) hE
  rw [repairError, card_alphabet, Nat.mul_left_comm u 6]
  exact (Nat.mul_le_mul_left 6 h).trans_eq (by ring)

theorem expansion_fraction (hu : u*J ≤ m) (ha : u*J*M ≤ m^2) (hm : u*m ≤ M)
    (hE : u*E ≤ C*(J*ν*k)) :
    u*expandError J ν m M k E ≤
      (10*C+528)*(Fintype.card (ExpansionIndex J ν m M)*k) := by
  have hp : u*J*(10*M) ≤ 10*m^2 := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ ha
  have he := move_fraction hu hp hE
  rw [card_expansionIndex]
  calc
    _ = M^4*(10*(u*moveError J ν m (10*M) k E)) +
        J*ν*m^4*(8*(u*m)*M^3)*k := by unfold expandError; ring
    _ ≤ M^4*(10*((C+12+4*10)*(J*ν*m^4*k))) + J*ν*m^4*(8*M*M^3)*k := by gcongr
    _ = _ := by ring

def lineHeight (J ν B : ℕ) := (2+J+B)^(12*J*ν)
def expansionBits (J ν b : ℕ) := 120*J*ν*b
def repairBits (J ν b : ℕ) := 72*J*ν*b

theorem lineHeight_bits {b : ℕ} (h : 2+J+B ≤ 2^b) (ν n : ℕ) :
    (lineHeight J ν B)^n ≤ 2^(n*12*J*ν*b) := by
  unfold lineHeight
  refine (Nat.pow_le_pow_left (Nat.pow_le_pow_left h _) _).trans_eq ?_
  rw [← pow_mul, ← pow_mul]
  congr 1
  ring

theorem expansion_bits {b : ℕ} (h : 2+J+B ≤ 2^b) (ν : ℕ) :
    (lineHeight J ν B)^10 ≤ 2^expansionBits J ν b :=
  lineHeight_bits h ν 10

theorem repair_bits {b : ℕ} (h : 2+J+B ≤ 2^b) (ν : ℕ) :
    (lineHeight J ν B)^6 ≤ 2^repairBits J ν b :=
  lineHeight_bits h ν 6

theorem paired_bits {b j r b' B' : ℕ} (h : 2+J+B ≤ 2^b) (h' : 2+j+B' ≤ 2^b') (ν : ℕ) :
    pairedSize (lineHeight J ν B) (lineHeight j r B') ≤
      2^(expansionBits J ν b + 22 * repairBits j r b') := by
  rw [pairedSize_eq, pow_add]
  refine Nat.mul_le_mul (expansion_bits h ν) ?_
  rw [Nat.mul_comm 22, pow_mul, show 132 = 6*22 by decide, pow_mul]
  exact Nat.pow_le_pow_left (repair_bits h' r) _

end Singmaster.Transport
