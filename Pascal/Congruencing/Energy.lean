module

public import Pascal.Vinogradov.Sums

/-!
# Moment pairs with a prescribed difference

The count is a sum of products of multiplicities. Applying twice the
product bound by the sum of squares shows that equal moments give the
largest count.
-/

@[expose] public section

namespace Singmaster.Vinogradov

open Finset

variable {α β : Type*} {k : ℕ}

private theorem count_fibers [DecidableEq β] (S : Finset α) (f g : α → β)
    (T : Finset β) (h : ∀ i ∈ S, f i ∈ T) :
    ((S ×ˢ S).filter fun z => f z.1 = g z.2).card =
      ∑ b ∈ T, (S.filter fun i => f i = b).card * (S.filter fun i => g i = b).card := by
  let E := (S ×ˢ S).filter fun z => f z.1 = g z.2
  have hE : (E.filter fun z => f z.1 ∈ T) = E :=
    filter_true_of_mem fun z hz => h z.1 (mem_product.mp (mem_filter.mp hz).1).1
  change E.card = _
  rw [← hE, ← sum_card_fiberwise_eq_card_filter E T (fun z => f z.1)]
  refine sum_congr rfl fun b _ => ?_
  rw [← card_product]
  apply congrArg Finset.card
  ext z
  simp only [E, mem_filter, mem_product]
  constructor
  · rintro ⟨⟨⟨hu,hv⟩,he⟩,hb⟩
    exact ⟨⟨hu,hb⟩,hv,he.symm.trans hb⟩
  · rintro ⟨⟨hu,he⟩,hv,hb⟩
    exact ⟨⟨⟨hu,hv⟩,he.trans hb.symm⟩,he⟩

theorem count_difference (S : Finset α) (m : α → Fin k → ℕ) (a b : Fin k → ℕ) :
    ((S ×ˢ S).filter fun z => a + m z.1 = b + m z.2).card ≤ energy S m := by
  classical
  let f := fun i => a + m i
  let g := fun i => b + m i
  let T := S.image f ∪ S.image g
  have hf : ∀ i ∈ S, f i ∈ T := fun i hi => mem_union_left _ (mem_image_of_mem _ hi)
  have hg : ∀ i ∈ S, g i ∈ T := fun i hi => mem_union_right _ (mem_image_of_mem _ hi)
  have hA := count_fibers S f f T hf
  have hB := count_fibers S g g T hg
  have hE : ((S ×ˢ S).filter fun z => f z.1 = f z.2).card = energy S m := by
    simp only [f, add_right_inj, energy]
  have hF : ((S ×ˢ S).filter fun z => g z.1 = g z.2).card = energy S m := by
    simp only [g, add_right_inj, energy]
  rw [hE] at hA
  rw [hF] at hB
  rw [count_fibers S f g T hf]
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℕ) by decide)
  rw [two_mul (energy S m), congrArg₂ (· + ·) hA hB, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [← mul_assoc, ← sq, ← sq]
  exact two_mul_le_add_sq _ _

end Singmaster.Vinogradov
