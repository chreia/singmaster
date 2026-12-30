module

public import Wide.FixedWide.Lift

/-!
# Ordinary and coded labels

The short axis consists of a single center. Its primary ordinary
coordinate is replaced by the radix. The full short center is
recovered from the coded digits at both the target and every helper.
-/

@[expose] public section

namespace Singmaster.FixedWide

open Products

structure Family (x t M k a : ℕ) where
  first : Fin x → Center t M
  second : Center t k
  numeral : Numeral a
  correct : numeral.value = (second.x : ℤ)

variable {x t M k a q m n N b : ℕ}

def target (a : ℕ) (h : Left t n m) (H : Left t N k) (hb : b ≤ m) :
    Family (b+1) t (m+b) k a where
  first := targetRow h hb
  second := targetRow H (Nat.zero_le k) 0
  numeral := Numeral.make (Numeral.root t (k*a)) a N
  correct := Numeral.make_value _ _ _

namespace Family

variable (F : Family x t M k a)

def ordinary (R : Type*) [NatCast R] : Grid (Fin x) (Fin 1) R where
  x i := (F.first i).x
  y _ := F.numeral.radix
  u i := (F.first i.1).v
  v _ := F.second.v

def input (i : Fin x × Fin 1) : Inputs a → ℤ :=
  Sum.elim F.numeral.digit ((F.ordinary ℤ).point i)

theorem cast_ordinary (R : Type*) [CommRing R] (i : Fin x × Fin 1) (j : Fin 4) :
    (((F.ordinary ℤ).point i j : ℤ) : R) = (F.ordinary R).point i j := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp [ordinary, Grid.point]

theorem ordinary_int (i : Fin x × Fin 1) :
    (F.ordinary ℤ).point i = fun j => ((F.ordinary ℕ).point i j : ℤ) := by
  funext j
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

theorem input_ordinary (i : Fin x × Fin 1) (j : Fin 4) :
    F.input i (.inr j) = (F.ordinary ℤ).point i j := rfl

theorem combined (i : Fin x × Fin 1) : combine (F.input i) = (F.second.x : ℤ) := F.correct

theorem unpack_input (R : Type*) [CommRing R] (i : Fin x × Fin 1) :
    unpack (fun j => (F.input i j : R)) =
      (Center.grid R F.first (fun _ : Fin 1 => F.second)).point i := by
  have hc : combine (fun j => (F.input i j : R)) = (F.second.x : R) := by
    simpa only [combine, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : R)) (F.combined i)
  funext j
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
  · exact F.cast_ordinary R i 0
  · exact hc
  · exact F.cast_ordinary R i 2
  · exact F.cast_ordinary R i 3

def lift (hM : 0 < M) (hk : 0 < k) (hq : 0 < q) (hcop : q.Coprime t) :
    Family x (positiveLift q t) M k a where
  first i := (F.first i).lift hM hq hcop
  second := F.second.lift hk hq hcop
  numeral := F.numeral.lift q (F.second.lift hk hq hcop).x
  correct := Numeral.lift_value _ _ _

theorem lift_congruent (hM : 0 < M) (hk : 0 < k) (hq : 0 < q) (hcop : q.Coprime t)
    (i : Fin x × Fin 1) (j : Inputs a) :
    (F.lift hM hk hq hcop).input i j ≡ F.input i j [ZMOD (q : ℤ)] := by
  obtain ⟨_,_,_,hx,hu⟩ := (F.first i.1).lift_spec hM hq hcop
  obtain ⟨_,_,_,hy,hw⟩ := F.second.lift_spec hk hq hcop
  rcases j with j | j
  · exact F.numeral.lift_digit (by rw [F.correct]; exact Int.natCast_modEq_iff.mpr hy) j
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
  · exact Int.natCast_modEq_iff.mpr hx
  · exact Int.natCast_modEq_iff.mpr (Nat.mod_modEq F.numeral.radix q)
  · exact Int.natCast_modEq_iff.mpr hu
  · exact Int.natCast_modEq_iff.mpr hw

theorem signed_congruent (hM : 0 < M) (hk : 0 < k) (hq : 0 < q) (hcop : q.Coprime t)
    (i : Fin x × Fin 1) (s : Inputs a → ℤ) :
    ∑ j, s j * (F.lift hM hk hq hcop).input i j ≡
      ∑ j, s j * F.input i j [ZMOD (q : ℤ)] :=
  sum_modEq _ fun j => (Int.ModEq.refl _).mul (F.lift_congruent hM hk hq hcop i j)

end Family
end Singmaster.FixedWide
