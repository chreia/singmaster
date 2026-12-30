module

public import Pascal.Products.WordAccounting
public import Pascal.Transport.Height

/-!
# Integer charges for products of transports

Tensor products of numerator matrices have row sums bounded by the
product of the row bounds. The same height also bounds the simultaneous
denominator, in particular on any padded layer. All products use the
sum of the assigned bit lengths.
-/

@[expose] public section

namespace Singmaster.Products

open Transport

variable {ι : Type*} [Fintype ι]
variable {t b A H m E Z : ℕ}

theorem product_bits {a L : ι → ℕ} (ha : ∀ i, a i ≤ 2^(L i)) :
    (∏ i, a i) ≤ 2^(∑ i, L i) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun i _ => ha i)

theorem product_bits_const {a : ι → ℕ} (ha : ∀ i, a i ≤ 2^b) :
    (∏ i, a i) ≤ 2^(Fintype.card ι * b) := by
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul] using
    (product_bits (L := fun _ => b) ha)

theorem card_prod_bits {α β : Type*} [Fintype α] [Fintype β]
    (ha : Fintype.card α ≤ 2^H) (hb : Fintype.card β ≤ 2^(b*H)) :
    Fintype.card (α × β) ≤ 2^((b+1)*H) := by
  rw [Fintype.card_prod, add_mul, one_mul, add_comm, pow_add]
  exact Nat.mul_le_mul ha hb

theorem card_pi_bits [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)] {L : ι → ℕ}
    (ha : ∀ i, Fintype.card (α i) ≤ 2^(L i*H)) :
    Fintype.card ((i : ι) → α i) ≤ 2^((∑ i, L i)*H) := by
  rw [Fintype.card_pi, Finset.sum_mul]
  exact product_bits ha

theorem bit_count_pow (hA : A ≤ 2^b) (hc : m*b ≤ Z) : A^m ≤ 2^Z := by
  apply (Nat.pow_le_pow_left hA _).trans
  rw [← Nat.pow_mul, Nat.mul_comm]
  exact Nat.pow_le_pow_right (by decide) hc

theorem Charged.of_bit_count (ht : 0 < t) (hb : 1 < bits t)
    (hA : A ≤ 2^b) (hc : 400*b ≤ dataHeight t * dataHeight t) :
    Charged t (dataHeight t) A :=
  Charged.of_binary ht hb (bit_count_pow hA hc)

theorem Charged.of_word_bits (ht : 0 < t) (hb : 1 < bits t)
    (hA : A ≤ 2^b) (hc : 400*m*b ≤ dataHeight t * dataHeight t) :
    Charged t (dataHeight t) (A^m) := by
  apply Charged.of_bit_count ht hb ((Nat.pow_le_pow_left hA _).trans_eq (pow_mul _ _ _).symm)
  exact le_trans (le_of_eq (by ac_rfl)) hc

theorem Charged.of_product_bits {a L : ι → ℕ} (ht : 0 < t) (hb : 1 < bits t)
    (ha : ∀ i, a i ≤ 2^(L i))
    (hc : 400*m*(∑ i, L i) ≤ dataHeight t * dataHeight t) :
    Charged t (dataHeight t) ((∏ i, a i)^m) :=
  Charged.of_word_bits ht hb (product_bits ha) hc

theorem charged_pair {B : ℕ} (ht : 0 < t) (hb : 1 < bits t)
    (hA : A ≤ 2^b) (hB : B ≤ 2^b) (hc : 800*m*b ≤ dataHeight t * dataHeight t) :
    Charged t (dataHeight t) ((A*B)^m) := by
  apply Charged.of_word_bits ht hb ((Nat.mul_le_mul hA hB).trans_eq (pow_add _ _ _).symm)
  exact le_trans (le_of_eq (by ring)) hc

section Tensors

variable [DecidableEq ι] {α β : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    {L d : ι → ℕ}

omit [∀ i, Fintype (β i)] in
theorem tensor_row_bound {R : ∀ i, Matrix (β i) (α i) ℤ}
    (hr : ∀ i, RowBound (R i) (2^(L i))) :
    RowBound (fun s r => ∏ i, R i (s i) (r i) :
      Matrix ((i : ι) → β i) ((i : ι) → α i) ℤ) (2^(∑ i, L i)) := by
  intro s
  simp only [Int.natAbs_prod]
  rw [← Fintype.prod_sum (fun i (j : α i) => (R i (s i) j).natAbs)]
  exact product_bits (fun i => hr i (s i))

variable [∀ i, DecidableEq (α i)] [∀ i, DecidableEq (β i)]

theorem layer_product_height {R : ∀ i, Layer (α i) (β i) (d i)}
    (hr : ∀ i, (R i).Height (2^(L i))) :
    (∏ i, d i) ≤ 2^(∑ i, L i) ∧
    RowBound (fun s r => ∏ i, (R i).num (s i) (r i) :
      Matrix ((i : ι) → β i) ((i : ι) → α i) ℤ) (2^(∑ i, L i)) ∧
    RowBound (fun s r => ∏ i, (R i).back (s i) (r i) :
      Matrix ((i : ι) → α i) ((i : ι) → β i) ℤ) (2^(∑ i, L i)) :=
  ⟨product_bits (fun i => (hr i).1), tensor_row_bound (fun i => (hr i).2.1),
    tensor_row_bound (fun i => (hr i).2.2)⟩

end Tensors

theorem transport_row_apply {α β : Type*} [Fintype α] {R : Matrix β α ℤ}
    (hR : RowBound R A) {f : α → ℤ} (hf : ∀ j, (f j).natAbs ≤ E) (i : β) :
    (∑ j, R i j * f j).natAbs ≤ A*E := by
  apply (Int.natAbs_sum_le _ _).trans
  apply le_trans _ (Nat.mul_le_mul_right _ (hR i))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul_left _ (hf j)

end Singmaster.Products
