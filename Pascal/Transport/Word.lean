module

public import Pascal.Transport.Congruence
public import Pascal.Transport.Box

/-!
# Bounded horizontal words for expansion and repair
-/

@[expose] public section

namespace Singmaster.Transport

open Mask

abbrev Move := Bool × ℤ
abbrev Word := List Move

namespace Word

/-- Product of elementary matrices, evaluated from left to right. -/
def run : Word → Mask
  | [] => 1
  | a :: w => axis a.1 a.2 * run w

@[simp] theorem run_nil : run [] = 1 := rfl
@[simp] theorem run_cons (a : Move) (w : Word) :
    run (a::w) = axis a.1 a.2 * run w := rfl

theorem run_append (w w' : Word) : run (w ++ w') = run w * run w' := by
  induction w with
  | nil => simp
  | cons a w ih => simp only [List.cons_append, run_cons, ih, mul_assoc]

/-- The upper bound r applies to each signed parameter. The divisor ℓ
is one for unrestricted expansion, and the simulation prime for repair. -/
def Controlled (ℓ r : ℕ) (w : Word) : Prop :=
  ∀ a ∈ w, a.2.natAbs ≤ r ∧ (ℓ : ℤ) ∣ a.2

variable {ℓ r m n : ℕ} {w w' : Word} {a : Move}

theorem controlled_cons : Controlled ℓ r (a::w) ↔
    (a.2.natAbs ≤ r ∧ (ℓ : ℤ) ∣ a.2) ∧ Controlled ℓ r w := by
  simp [Controlled]

theorem controlled_append :
    Controlled ℓ r (w ++ w') ↔ Controlled ℓ r w ∧ Controlled ℓ r w' := by
  simp only [Controlled, List.forall_mem_append]

@[simp] theorem controlled_nil : Controlled ℓ r [] := by simp [Controlled]

theorem Controlled.take (hw : Controlled ℓ r w) (i : ℕ) : Controlled ℓ r (w.take i) :=
  fun a ha => hw a (List.mem_of_mem_take ha)

theorem Controlled.run_bounded (hw : Controlled ℓ r w) : Bounded (w.length*r) (run w) := by
  induction w with
  | nil => exact bounded_one _
  | cons a w ih =>
    obtain ⟨⟨ha,_⟩,hw⟩ := controlled_cons.mp hw
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm, run_cons]
    exact (bounded_axis _ ha).mul (ih hw)

theorem Controlled.prefix (hw : Controlled ℓ r w) (h : w.length ≤ n) (i : ℕ) :
    Bounded (n*r) (run (w.take i)) :=
  (hw.take i).run_bounded.mono (Nat.mul_le_mul_right _ (by rw [List.length_take]; omega))

def block (a b : ℤ) : Word := [(false,a), (true,b), (false,-a), (true,-b)]

@[simp] theorem run_block (a b : ℤ) : run (block a b) = central (a*b) := by
  simp only [block, run_cons, run_nil, mul_one, ← mul_assoc, commutator]

theorem controlled_block {a b : ℤ} (ha : a.natAbs ≤ r) (hb : b.natAbs ≤ r)
    (h₁ : (ℓ : ℤ) ∣ a) (h₂ : (ℓ : ℤ) ∣ b) :
    Controlled ℓ r (block a b) := by
  simp [block, controlled_cons, ha, hb, h₁, h₂]

/-- Two base-m digits suffice for the central coordinate. -/
def expansion (m : ℕ) (g : Mask) : Word :=
  [(true,g.y),(false,g.x)] ++ block (g.z % m) 1 ++ block m (g.z / m)

@[simp] theorem expansion_length (m : ℕ) (g : Mask) : (expansion m g).length = 10 := rfl

@[simp] theorem run_expansion (m : ℕ) (g : Mask) : run (expansion m g) = g := by
  rw [expansion, run_append, run_append, run_block, run_block, mul_one, mul_assoc,
    ← central_add, Int.emod_add_mul_ediv]
  simp only [run_cons, run_nil, mul_one, ordered]

theorem expansion_controlled {g : Mask} (hg : g ∈ box m) :
    Controlled 1 m (expansion m g) := by
  have hb := bounded_of_mem_box hg
  obtain ⟨hx,hy,hz⟩ := mem_box.mp hg
  have hm : 0 < m := by omega
  have hz' : (g.z / m).natAbs ≤ m := by
    have hlo := Int.ediv_nonneg hz.1 (show (0 : ℤ) ≤ m by omega)
    have hhi : g.z / m < (m : ℤ) := (Int.ediv_lt_iff_lt_mul (by omega)).mpr
      (by simpa only [Nat.cast_mul] using hz.2)
    omega
  rw [expansion, controlled_append, controlled_append]
  refine ⟨⟨?_, controlled_block (reduced_bound hm g.z) (by simp; omega)
    (by simp) (by simp)⟩, controlled_block (by simp) hz' (by simp) (by simp)⟩
  simp [controlled_cons, hb.1, hb.2.1]

end Word
end Singmaster.Transport
