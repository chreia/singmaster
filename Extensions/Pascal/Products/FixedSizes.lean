module

public import Pascal.Products.AlphabetSizes
public import Pascal.Products.PacketSize

/-!
# Fixed constants and the depth of the transport interval

The ordinary dimension ratio grows as the fourth power of the number
of blocks. A fixed fractional power of the height absorbs every fixed
polynomial in the bit length.
-/

@[expose] public section

namespace Singmaster.Products

variable {t r e L N C D P n b m p R d K : ℕ}

theorem rowConstant_scale (r e L C D P : ℕ) :
    rowConstant r e L C D P = rowConstant r e 1 C D P * L^4 := by
  unfold rowConstant matrixConstant
  ring

theorem rowConstant_pos (r : ℕ) (he : 0 < e) (hL : 0 < L) (C D : ℕ) (hP : 0 < P) :
    0 < rowConstant r e L C D P :=
  matrixConstant_pos (Nat.succ_pos _) he
    (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) hL) hP)

theorem rowConstant_bits (r e n C D P : ℕ) :
    rowConstant r e (4^n) C D P ≤ 2^(bits (rowConstant r e 1 C D P) + 8*n) := by
  rw [rowConstant_scale, pow_add]
  apply Nat.mul_le_mul
  · by_cases h : 0 < rowConstant r e 1 C D P
    · exact (lt_two_pow_bits h).le
    · exact (le_of_not_gt h).trans (Nat.zero_le _)
  · rw [show 4 = 2^2 by decide, ← pow_mul, ← pow_mul, show 2*(n*2^2)=8*n by ring]

theorem depth_scale (hd : d+R ≤ heightIndex t) :
    depth t (d+R) * 4^R = depth t d := by
  rw [depth, depth, ← pow_add, show heightIndex t - (d+R) + R = heightIndex t - d by omega]

theorem depth_positive (t d : ℕ) : 0 < depth t d := Nat.pow_pos (by decide)

theorem depth_le_height (t d : ℕ) : depth t d ≤ dataHeight t :=
  Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.sub_le _ _)

theorem height_power_le_depth (hd : d ≤ heightIndex t)
    (h : expThreshold (p*4^d) ≤ dataHeight t) :
    (dataHeight t + 1)^p ≤ 2^(depth t d) := by
  apply (Nat.pow_le_pow_iff_left (pow_ne_zero d (by decide : 4 ≠ 0))).mp
  rw [← pow_mul, ← pow_mul, depth_mul hd]
  exact pow_succ_le_two_pow h

theorem scaled_power_le_depth (hd : d ≤ heightIndex t)
    (h : expThreshold ((p+1)*4^d) ≤ dataHeight t) (hK : K ≤ dataHeight t) :
    K*(dataHeight t)^p ≤ 2^(depth t d) := by
  apply le_trans _ (height_power_le_depth hd h)
  rw [pow_succ']
  exact Nat.mul_le_mul (hK.trans (Nat.le_succ _)) (Nat.pow_le_pow_left (Nat.le_succ _) _)

theorem sample_cap (hb : 24 ≤ bits t) (hp : p ∈ samplePrimes t)
    (hd : d ≤ heightIndex t)
    (h : expThreshold (12*4^d) ≤ dataHeight t) : p^2 ≤ 2^(depth t d) :=
  (sample_modulus hb hp).2.1.trans
    ((Nat.pow_le_pow_left ((bits_le_height t).trans (Nat.le_succ _)) 12).trans
      (height_power_le_depth hd h))

theorem sample_nodes (hb : 24 ≤ bits t) (hp : p ∈ samplePrimes t)
    (hK : 4*K ≤ bits t) : K * dataHeight t < p := by
  obtain ⟨_,hl,_⟩ := mem_samplePrimes hb hp
  apply lt_of_le_of_lt _ hl
  calc
    K * dataHeight t ≤ K*(4*bits t) := Nat.mul_le_mul_left _ (height_le_bits (by omega))
    _ = (4*K)*bits t := by ac_rfl
    _ ≤ bits t * bits t := Nat.mul_le_mul_right _ hK
    _ = bits t ^ 2 := (sq _).symm
    _ ≤ bits t ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)

end Singmaster.Products
