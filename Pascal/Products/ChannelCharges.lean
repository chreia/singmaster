module

public import Pascal.Products.Channel

/-!
# Simultaneous transport charges

A single channel at the target occupies at most K q times the
terminal depth in bits. Helpers use the depth one interval earlier.
The total channel count times q is at most H, so a fixed choice of
depth works independently of the number of blocks.
-/

@[expose] public section

namespace Singmaster.Products.Plan.Ready

variable {σ : Plan} {t K A B TA TH : ℕ} (h : σ.Ready t)

include h

theorem value_gt_one : 1 < t := by
  have hb := h.bits_large
  by_contra! ht
  obtain (rfl|rfl) : t = 0 ∨ t = 1 := by omega
  · exact (by decide : ¬ 24 ≤ bits 0) hb
  · exact (by decide : ¬ 24 ≤ bits 1) hb

theorem bits_gt_one : 1 < bits t := (by decide : 1 < 24).trans_le h.bits_large

theorem buffer_fit : σ.v + σ.R ≤ heightIndex t :=
  (Nat.add_le_add_left (by omega : σ.R ≤ 2*σ.R) σ.v).trans h.depth_fit

theorem terminal_depth : depth t σ.v * 4^σ.v = dataHeight t := depth_mul h.target_fit

theorem buffer_depth : depth t (σ.v+σ.R) * 4^σ.R = depth t σ.v :=
  depth_scale h.buffer_fit

theorem inner_depth : depth t σ.inner * 4^σ.R = depth t (σ.v+σ.R) := by
  have he : σ.inner = σ.v+σ.R+σ.R := by unfold Plan.inner; omega
  have hi := h.depth_fit
  rw [he] at hi ⊢
  exact depth_scale hi

theorem target_bits (hK : 400*K ≤ 4^σ.v) (hA : A ≤ K * σ.packet t * depth t σ.v) :
    400*(σ.channels*A) ≤ dataHeight t * dataHeight t := by
  apply (Nat.mul_le_mul_left 400 (Nat.mul_le_mul_left σ.channels hA)).trans
  calc
    _ = (σ.channels * σ.packet t) * (depth t σ.v * (400*K)) := by ac_rfl
    _ ≤ dataHeight t * (depth t σ.v * 4^σ.v) :=
      Nat.mul_le_mul h.channel_le (Nat.mul_le_mul_left _ hK)
    _ = _ := by rw [h.terminal_depth]

theorem helper_bits (hK : 400*K ≤ 4^σ.v) (hm : σ.m ≤ 4^σ.R)
    (hB : B ≤ K * σ.packet t * depth t (σ.v+σ.R)) :
    400*σ.m*(σ.channels*B) ≤ dataHeight t * dataHeight t := by
  rw [show 400*σ.m*(σ.channels*B) = 400*(σ.channels*(B*σ.m)) by ac_rfl]
  apply h.target_bits hK
  exact (Nat.mul_le_mul hB hm).trans_eq (by rw [Nat.mul_assoc, h.buffer_depth])

theorem transport_charges (hK : 400*K ≤ 4^σ.v) (hm : σ.m ≤ 4^σ.R)
    (hA : A ≤ K * σ.packet t * depth t σ.v)
    (hB : B ≤ K * σ.packet t * depth t (σ.v+σ.R))
    (hTA : TA ≤ 2^(σ.channels*A)) (hTH : TH ≤ 2^(σ.channels*B)) :
    Charged t (dataHeight t) TA ∧ Charged t (dataHeight t) (TH^σ.m) :=
  ⟨Charged.of_bit_count (Nat.zero_lt_of_lt h.value_gt_one) h.bits_gt_one hTA
    (h.target_bits hK hA),
   Charged.of_word_bits (Nat.zero_lt_of_lt h.value_gt_one) h.bits_gt_one hTH
    (h.helper_bits hK hm hB)⟩

theorem transport_products {ι : Type*} [Fintype ι] {a b : ι → ℕ}
    (hι : Fintype.card ι = σ.channels) (hK : 400*K ≤ 4^σ.v) (hm : σ.m ≤ 4^σ.R)
    (hA : A ≤ K * σ.packet t * depth t σ.v)
    (hB : B ≤ K * σ.packet t * depth t (σ.v+σ.R))
    (ha : ∀ i, a i ≤ 2^A) (hb : ∀ i, b i ≤ 2^B) :
    Charged t (dataHeight t) (∏ i, a i) ∧
      Charged t (dataHeight t) ((∏ i, b i)^σ.m) := by
  apply h.transport_charges hK hm hA hB
  · rw [← hι]
    exact product_bits_const ha
  · rw [← hι]
    exact product_bits_const hb

end Singmaster.Products.Plan.Ready
