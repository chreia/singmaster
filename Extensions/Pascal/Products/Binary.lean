module

public import Pascal.Products.Simulation

/-!
# The common height and dyadic coordinate caps

The first power of four at least as large as the bit length of t satisfies
t < 2^H ≤ t^4 whenever t ≥ 2. Every fixed dyadic division of this height
is exact once its exponent is large enough.
-/

@[expose] public section

namespace Singmaster.Products

open Singmaster.Majority

variable {t H j d x a B L k u J C D : ℕ}

def heightIndex (t : ℕ) : ℕ := Nat.clog 4 (bits t)

def dataHeight (t : ℕ) : ℕ := 4^(heightIndex t)

def depth (t d : ℕ) : ℕ := 4^(heightIndex t - d)

theorem bits_le_height (t : ℕ) : bits t ≤ dataHeight t :=
  Nat.le_pow_clog (by decide : 1 < 4) _

theorem height_pos (t : ℕ) : 0 < dataHeight t := Nat.pow_pos (by decide : 0 < 4)

theorem lt_two_pow_bits (ht : 0 < t) : t < 2^(bits t) :=
  (Nat.log2_lt ht.ne').mp (Nat.lt_succ_self _)

theorem lt_two_pow_height (ht : 0 < t) : t < 2^(dataHeight t) :=
  (lt_two_pow_bits ht).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (bits_le_height _))

theorem height_le (hb : 1 < bits t) : dataHeight t ≤ 4 * Nat.log2 t := by
  have hx : 0 < heightIndex t :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 4)).mpr (by simpa using hb)
  have hl : 4^(heightIndex t - 1) ≤ Nat.log2 t := by
    simpa only [bits, heightIndex, Nat.pred_eq_sub_one, Nat.lt_succ_iff] using
      Nat.pow_pred_clog_lt_self 4 hb
  rw [dataHeight, show heightIndex t = heightIndex t - 1 + 1 from
    (Nat.sub_add_cancel hx).symm, pow_succ']
  exact Nat.mul_le_mul_left _ hl

theorem height_le_bits (hb : 1 < bits t) : dataHeight t ≤ 4 * bits t :=
  (height_le hb).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

theorem two_pow_height_le (ht : 0 < t) (hb : 1 < bits t) : 2^(dataHeight t) ≤ t^4 := by
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) (height_le hb)).trans
  rw [Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left ((Nat.le_log2 ht.ne').mp le_rfl) _

theorem heightIndex_ge (h : 4^j ≤ bits t) : j ≤ heightIndex t :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 4)).mp (h.trans (bits_le_height _))

theorem depth_mul (hd : d ≤ heightIndex t) : depth t d * 4^d = dataHeight t :=
  Nat.pow_sub_mul_pow 4 hd

theorem depth_div (hd : d ≤ heightIndex t) : dataHeight t / 4^d = depth t d := by
  rw [← depth_mul hd, Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < 4))]

theorem coordinate_cap (ht : 0 < t) (hd : d ≤ heightIndex t)
    (ha : 4^d ≤ a) (hx : (x+1)^a ≤ t) : x+1 < 2^(depth t d) := by
  apply (Nat.pow_lt_pow_iff_left (pow_ne_zero d (by decide : 4 ≠ 0))).mp
  rw [← Nat.pow_mul, depth_mul hd]
  exact ((Nat.pow_le_pow_right (Nat.succ_pos _) ha).trans hx).trans_lt (lt_two_pow_height ht)

theorem budget_order_le (b : Budget L k u J C D) : 3*(J+1) ≤ L*u := by
  have h := b.order_le.trans (Nat.le_mul_of_pos_left _ b.blocks)
  omega

/-- A height charged in binary units becomes one hundredth of H log t. -/
theorem binary_cost (ht : 0 < t) (hb : 1 < bits t)
    (hx : B^400 ≤ 2^(dataHeight t * dataHeight t)) :
    B^100 ≤ t^(dataHeight t) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  rw [← Nat.pow_mul B, show 100 * 4 = 400 by decide]
  apply hx.trans
  rw [Nat.pow_mul 2, pow_right_comm t]
  exact Nat.pow_le_pow_left (two_pow_height_le ht hb) _

/-- A fixed multiple of H bits is absorbed by a large enough height. -/
theorem linear_bit_cost {K n : ℕ} (hK : n*K ≤ H) (hx : B ≤ 2^(K*H)) :
    B^n ≤ 2^(H*H) := by
  apply (Nat.pow_le_pow_left hx _).trans
  rw [← Nat.pow_mul, show K*H*n = n*K*H by ac_rfl]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_right _ hK)

end Singmaster.Products
