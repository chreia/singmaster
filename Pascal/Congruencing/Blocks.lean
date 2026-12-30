module

public import Pascal.Congruencing.Energy

/-!
# Separating selected blocks from the residual equations

For a fixed pair of selected blocks, the other coordinates must realize
one moment difference. Counting the pairs first bounds the mixed mean
value by the number of possible pairs times the residual energy.
-/

@[expose] public section

namespace Singmaster.Vinogradov

open Finset

variable {k s d : ℕ}

private theorem pair_count {α β : Type*} [DecidableEq α] (G : Finset α) (F : α → Finset β)
    (S : Finset (α × β)) (hF : ∀ x, (F x).card ≤ d)
    (hS : ∀ z ∈ S, z.1 ∈ G ∧ z.2 ∈ F z.1) :
    S.card ≤ G.card * d := by
  rw [mul_comm]
  have hf : S.image Prod.fst ⊆ G := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact (hS z hz).1
  refine le_trans (S.card_le_mul_card_image (f := Prod.fst) d ?_)
    (Nat.mul_le_mul_left _ (card_le_card hf))
  intro a _
  refine le_trans (card_le_card_of_injOn Prod.snd ?_ ?_) (hF a)
  · intro z hz
    obtain ⟨hz,ha⟩ := mem_filter.mp hz
    exact ha ▸ (hS z hz).2
  · intro z hz w hw he
    exact Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm) he

theorem mixed_le_pairs (G : Finset (Fin k → ℕ)) (S : Finset ℕ)
    (F : (Fin k → ℕ) → Finset (Fin k → ℕ))
    (hF : ∀ x, (F x).card ≤ d)
    (hS : ∀ x ∈ G, ∀ y ∈ G, ∀ u ∈ cube s S, ∀ v ∈ cube s S,
      moment k x + moment k u = moment k y + moment k v → y ∈ F x) :
    mixed G s S ≤ G.card * d * energy (cube s S) (moment k) := by
  let U := cube s S
  let E := ((G ×ˢ U) ×ˢ (G ×ˢ U)).filter fun z => combined k z.1 = combined k z.2
  let pick := fun z : ((Fin k → ℕ) × (Fin s → ℕ)) × ((Fin k → ℕ) × (Fin s → ℕ)) =>
    (z.1.1,z.2.1)
  have hc : (E.image pick).card ≤ G.card * d := by
    apply pair_count G F _ hF
    intro b hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp hz
    obtain ⟨hx,hu⟩ := mem_product.mp h₁
    obtain ⟨hy,hv⟩ := mem_product.mp h₂
    exact ⟨hx,hS _ hx _ hy _ hu _ hv he⟩
  change E.card ≤ _
  rw [mul_comm (G.card * d)]
  refine le_trans (E.card_le_mul_card_image (f := pick) _ ?_) (Nat.mul_le_mul_left _ hc)
  intro b _
  refine le_trans ?_ (count_difference U (moment k) (moment k b.1) (moment k b.2))
  apply card_le_card_of_injOn (fun z => (z.1.2,z.2.2))
  · intro z hz
    obtain ⟨hzE,hbz⟩ := mem_filter.mp hz
    obtain ⟨hzP,he⟩ := mem_filter.mp hzE
    obtain ⟨h₁,h₂⟩ := mem_product.mp hzP
    rw [← hbz]
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp h₁).2, (mem_product.mp h₂).2⟩,he⟩
  · intro z hz w hw he
    have h := (mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    obtain ⟨h₃,h₄⟩ := Prod.mk.inj he
    exact Prod.ext (Prod.ext h₁ h₃) (Prod.ext h₂ h₄)

end Singmaster.Vinogradov
