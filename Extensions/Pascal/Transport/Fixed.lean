module

public import Pascal.Transport.Estimate

/-!
# A single alphabet for a path of box enlargements

If the local cardinalities divide D, each step acts on Fin D. Independent
permutations of the inputs and outputs place the chosen box coordinate
in the same canonical order at every occurrence of a radius.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Transport

variable {D J ν m M d : ℕ}

def boxOrder (h : m^4 ∣ D) : Fin D ≃ Symbol m × Fin (D/m^4) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, card_symbol,
      Nat.mul_div_cancel' h])

def canonical (D m : ℕ) (i : Fin D) : Mask :=
  if h : m^4 ∣ D then (boxOrder h i).1.val else 1

theorem canonical_bounded (D m : ℕ) (i : Fin D) : Mask.Bounded m (canonical D m i) := by
  unfold canonical
  split
  · exact bounded_of_mem_box (boxOrder _ i).1.property
  · exact Mask.bounded_one _

variable {α β : Type*} [Fintype α] [Fintype β]

theorem factor_card (hd : 0 < D) (hc : Fintype.card α = D) (f : α ≃ Symbol m × β) :
    m^4 ∣ D ∧ Fintype.card β = D/m^4 := by
  have he := (Fintype.card_congr f).symm.trans hc
  rw [Fintype.card_prod, card_symbol] at he
  have hp : 0 < m^4 := Nat.pos_of_mul_pos_right (he.symm ▸ hd : 0 < m^4 * Fintype.card β)
  exact ⟨⟨_,he.symm⟩, by rw [← he, Nat.mul_div_cancel_left _ hp]⟩

def place (hd : 0 < D) (hc : Fintype.card α = D) (f : α ≃ Symbol m × β) : Fin D ≃ α :=
  let h := factor_card hd hc f
  let g : Fin (D/m^4) ≃ β := Fintype.equivOfCardEq (by rw [Fintype.card_fin,h.2])
  ((boxOrder h.1).trans (Equiv.prodCongr (Equiv.refl _) g)).trans f.symm

theorem place_label (hd : 0 < D) (hc : Fintype.card α = D) (f : α ≃ Symbol m × β)
    (i : Fin D) : (f (place hd hc f i)).1.val = canonical D m i := by
  simp [place,canonical,(factor_card hd hc f).1]

def order (J ν m M : ℕ) := J*ν*m^4*M^4
abbrev Extra (D J ν m M : ℕ) := Fin (D/order J ν m M)
abbrev Enlarged (D J ν m M : ℕ) := ExpansionIndex J ν m M × Extra D J ν m M

theorem card_enlarged (hd : order J ν m M ∣ D) :
    Fintype.card (Enlarged D J ν m M) = D := by
  rw [Fintype.card_prod, card_expansionIndex, Fintype.card_fin]
  exact Nat.mul_div_cancel' hd

def firstProjection (D J ν m M : ℕ) :
    Enlarged D J ν m M ≃ Symbol m × (Node J ν × Symbol M × Extra D J ν m M) where
  toFun i := (i.1.1.2, i.1.1.1, i.1.2, i.2)
  invFun i := (((i.2.1,i.1),i.2.2.1),i.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def lastProjection (D J ν m M : ℕ) :
    Enlarged D J ν m M ≃ Symbol M × (Alphabet J ν m × Extra D J ν m M) where
  toFun i := (i.1.2, i.1.1, i.2)
  invFun i := ((i.2.1,i.1),i.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def front (hp : 0 < D) (hd : order J ν m M ∣ D) : Fin D ≃ Enlarged D J ν m M :=
  place hp (card_enlarged hd) (firstProjection D J ν m M)

def rear (hp : 0 < D) (hd : order J ν m M ∣ D) : Fin D ≃ Enlarged D J ν m M :=
  place hp (card_enlarged hd) (lastProjection D J ν m M)

theorem front_label (hp : 0 < D) (hd : order J ν m M ∣ D) (i : Fin D) :
    initial (front hp hd i).1 = canonical D m i :=
  place_label hp (card_enlarged hd) (firstProjection D J ν m M) i

theorem rear_label (hp : 0 < D) (hd : order J ν m M ∣ D) (i : Fin D) :
    terminal (rear hp hd i).1 = canonical D M i :=
  place_label hp (card_enlarged hd) (lastProjection D J ν m M) i

def fixedStep (L : Line J ν d) (hp : 0 < D) (hd : order J ν m M ∣ D) :
    Layer (Fin D) (Fin D) (d^10) :=
  (Layer.repeated (Extra D J ν m M) (expansion L m M)).relabel (front hp hd) (rear hp hd)

variable {K : Type*} [Field K] {U V : Type*}
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [Module.Finite K U]
  {F : Mask → U →ₗ[K] V} {L : Line J ν d} {h : ℕ} {t : ℚ}

theorem fixedStep_estimate (hp : 0 < D) (hd : order J ν m M ∣ D)
    (he : Estimate F initial terminal (expansion L m M) h t) :
    Estimate F (canonical D m) (canonical D M) (fixedStep L hp hd) h t := by
  have hr := (he.repeated (Extra D J ν m M)).relabel (front hp hd) (rear hp hd)
  simpa only [Function.comp_def, front_label, rear_label] using! hr

end Singmaster.Transport
