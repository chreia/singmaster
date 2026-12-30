module

public import Pascal.Packet.Coordinates

/-!
# Finite monomial indices

The aperture restriction controls the early weight in addition to
the ambient cutoff. Comparing rectangular boxes gives explicit bounds
for all three index sets and for the loss on shrinking the aperture.
-/

@[expose] public section

namespace Singmaster.Packet

open Coord

abbrev Small (p A : ℕ) := {i : Exp // weight (total p) i ≤ A}
abbrev Ambient (p N : ℕ) := Small p N
abbrev Allowed (p N A : ℕ) := {i : Ambient p N // weight (early p) i.val ≤ A}

/-- Separate bounds for the three base, two late and one central positive slots. -/
abbrev Box (n r s : ℕ) :=
  Fin (n+1) × Fin (n+1) × Fin (n+1) × Fin (r+1) × Fin (r+1) × Fin (s+1)

theorem box_card (n r s : ℕ) :
    Fintype.card (Box n r s) = (n+1)^3*(r+1)^2*(s+1) := by
  simp only [Box, Fintype.card_prod, Fintype.card_fin]
  ring

variable {p N A A' : ℕ}

def widen (h : A ≤ N) (i : Small p A) : Ambient p N := ⟨i.val, i.property.trans h⟩

def includeSmall (h : A ≤ N) (i : Small p A) : Allowed p N A :=
  ⟨widen h i, (early_le_total p i.val).trans i.property⟩

theorem includeSmall_inj (h : A ≤ N) : Function.Injective (includeSmall (p := p) h) := by
  intro i j hij
  exact Subtype.ext (congrArg (fun k => k.val.val) hij)

def expand (h : A' ≤ A) (i : Allowed p N A') : Allowed p N A :=
  ⟨i.val, i.property.trans h⟩

theorem expand_inj (h : A' ≤ A) : Function.Injective (expand (p := p) (N := N) h) := by
  intro i j hij
  exact Subtype.ext (congrArg (fun t : Allowed p N A => t.val) hij)

noncomputable def boxExp {n r s : ℕ} (j : Box n r s) : Exp :=
  Finsupp.equivFunOnFinite.symm
    (slots j.1.val j.2.1.val j.2.2.1.val j.2.2.2.1.val j.2.2.2.2.1.val j.2.2.2.2.2.val)

theorem boxExp_inj {n r s : ℕ} : Function.Injective (@boxExp n r s) := by
  intro i j hij
  exact Prod.ext (Fin.ext (congrArg (fun k => k x) hij))
    (Prod.ext (Fin.ext (congrArg (fun k => k y) hij))
      (Prod.ext (Fin.ext (congrArg (fun k => k z) hij))
        (Prod.ext (Fin.ext (congrArg (fun k => k u) hij))
          (Prod.ext (Fin.ext (congrArg (fun k => k v) hij))
            (Fin.ext (congrArg (fun k => k w) hij))))))

variable [Fact p.Prime]

theorem limits (i : Ambient p N) :
    i.val x < N+1 ∧ i.val y < N+1 ∧ i.val z < N+1 ∧ i.val u < N/p+1 ∧
    i.val v < N/p+1 ∧ i.val w < N/p+1 := by
  have h := i.property
  simp only [weight, total, slots, Nat.one_mul] at h
  rw [Nat.lt_succ_iff, Nat.lt_succ_iff, Nat.lt_succ_iff, Nat.lt_succ_iff,
    Nat.lt_succ_iff, Nat.lt_succ_iff]
  simp only [Nat.le_div_iff_mul_le (Fact.out : p.Prime).pos, Nat.mul_comm _ p]
  omega

def ambientBox (i : Ambient p N) : Box N (N/p) (N/p) :=
  ⟨⟨i.val x, (limits i).1⟩, ⟨i.val y, (limits i).2.1⟩, ⟨i.val z, (limits i).2.2.1⟩,
    ⟨i.val u, (limits i).2.2.2.1⟩, ⟨i.val v, (limits i).2.2.2.2.1⟩,
    ⟨i.val w, (limits i).2.2.2.2.2⟩⟩

theorem ambientBox_inj : Function.Injective (ambientBox (p := p) (N := N)) := by
  have h (i : Ambient p N) : boxExp (ambientBox i) = i.val := by
    ext s
    cases s <;> rfl
  intro i j hij
  exact Subtype.ext ((h i).symm.trans ((congrArg boxExp hij).trans (h j)))

noncomputable instance smallFintype : Fintype (Small p N) :=
  Fintype.ofInjective ambientBox ambientBox_inj

theorem ambient_count :
    Fintype.card (Ambient p N) ≤ (N+1)^3*(N/p+1)^3 := by
  have h := Fintype.card_le_of_injective ambientBox (ambientBox_inj (p := p) (N := N))
  rw [box_card, mul_assoc, ← pow_succ] at h
  exact h

theorem allowed_count : Fintype.card (Allowed p N A) ≤ Fintype.card (Ambient p N) :=
  Fintype.card_subtype_le _

theorem small_count (h : A ≤ N) :
    Fintype.card (Small p A) ≤ Fintype.card (Allowed p N A) :=
  Fintype.card_le_of_injective (includeSmall h) (includeSmall_inj h)

theorem allowed_mono (h : A' ≤ A) :
    Fintype.card (Allowed p N A') ≤ Fintype.card (Allowed p N A) :=
  Fintype.card_le_of_injective (expand h) (expand_inj h)

omit [Fact p.Prime] in
private theorem inner_bound (i : Box (A/6) (A/6/p) (A/6/p)) :
    weight (total p) (boxExp i) ≤ A := by
  have hb (j : Fin (A/6/p+1)) : p*j.val ≤ A/6 :=
    (Nat.mul_le_mul_left p (Nat.le_of_lt_succ j.isLt)).trans (Nat.mul_div_le _ _)
  have hu := hb i.2.2.2.1
  have hv := hb i.2.2.2.2.1
  have hw := hb i.2.2.2.2.2
  simp only [weight, total, slots, Nat.one_mul]
  change i.1.val + (i.2.1.val + (i.2.2.1.val + (p*i.2.2.2.1.val +
    (p*i.2.2.2.2.1.val + p*i.2.2.2.2.2.val)))) ≤ A
  omega

theorem small_lower : (A/6+1)^3*(A/6/p+1)^3 ≤ Fintype.card (Small p A) := by
  let f : Box (A/6) (A/6/p) (A/6/p) → Small p A := fun i => ⟨boxExp i, inner_bound i⟩
  have hf : Function.Injective f := fun _ _ h => boxExp_inj (congrArg Subtype.val h)
  have h := Fintype.card_le_of_injective f hf
  rw [box_card, mul_assoc, ← pow_succ] at h
  exact h

theorem small_pos : 0 < Fintype.card (Small p A) :=
  lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.pow_pos (Nat.succ_pos _)))
    small_lower

abbrev Lost (p N A A' : ℕ) :=
  {i : Allowed p N A // ¬weight (early p) i.val.val ≤ A'}

def lostBox (i : Lost p N A A') : Box N (N/p) (A/p-A'/p) :=
  let j := ambientBox i.val.val
  ⟨j.1, j.2.1, j.2.2.1, j.2.2.2.1, j.2.2.2.2.1,
   ⟨weight (early p) i.val.val.val / p - A'/p,
    Nat.lt_succ_of_le (Nat.sub_le_sub_right (Nat.div_le_div_right i.val.property) _)⟩⟩

theorem lostBox_inj : Function.Injective (lostBox (p := p) (N := N) (A := A) (A' := A')) := by
  intro i j h
  let a := i.val.val.val
  let b := j.val.val.val
  have hx : a x = b x := congrArg (fun t => t.1.val) h
  have hy : a y = b y := congrArg (fun t => t.2.1.val) h
  have hz : a z = b z := congrArg (fun t => t.2.2.1.val) h
  have hu : a u = b u := congrArg (fun t => t.2.2.2.1.val) h
  have hv : a v = b v := congrArg (fun t => t.2.2.2.2.1.val) h
  have hw : weight (early p) a / p - A'/p = weight (early p) b / p - A'/p :=
    congrArg (fun t => t.2.2.2.2.2.val) h
  have ha : A'/p ≤ weight (early p) a / p := Nat.div_le_div_right (lt_of_not_ge i.property).le
  have hb : A'/p ≤ weight (early p) b / p := Nat.div_le_div_right (lt_of_not_ge j.property).le
  have he : weight (early p) a / p = weight (early p) b / p := by omega
  have he' (e : Exp) :
      weight (early p) e / p = (e x + e y + e z) / p + e w := by
    simp only [weight, early, slots, Nat.one_mul, Nat.zero_mul, Nat.zero_add, ← Nat.add_assoc]
    exact Nat.add_mul_div_left _ _ (Fact.out : p.Prime).pos
  rw [he', he', hx, hy, hz] at he
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  change a = b
  ext s
  cases s
  · exact hx
  · exact hy
  · exact hz
  · exact hu
  · exact hv
  · exact Nat.add_left_cancel he

theorem loss_count :
    Fintype.card (Allowed p N A) - Fintype.card (Allowed p N A') ≤
      (N+1)^3*(N/p+1)^2*(A/p-A'/p+1) := by
  let P := fun i : Allowed p N A => weight (early p) i.val.val ≤ A'
  let f : {i // P i} → Allowed p N A' := fun i => ⟨i.val.val,i.property⟩
  have hf : Function.Injective f := by
    intro i j h
    exact Subtype.ext (Subtype.ext (congrArg (fun t : Allowed p N A' => t.val) h))
  have hlo := Fintype.card_le_of_injective f hf
  have hhi := Fintype.card_le_of_injective lostBox
    (lostBox_inj (p := p) (N := N) (A := A) (A' := A'))
  rw [box_card] at hhi
  rw [show Fintype.card (Lost p N A A') = _ from Fintype.card_subtype_compl P] at hhi
  exact (Nat.sub_le_sub_left hlo _).trans hhi

end Singmaster.Packet

