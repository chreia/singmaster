module

public import Bridge.Wiring

/-!
# Reading the center and a smaller jet at five sites

The middle site transports a weight depending on the center. The
simultaneous corner maps recover a common label while retaining
the original masked transport in each block.
-/

@[expose] public section
open ArithmeticProofFramework Finset Real
noncomputable section
namespace Singmaster.Arithmetic
open Site

variable {X Λ J L P R E A N H : Type} [DecidableEq A] [DecidableEq N]

abbrev Observed (X H : Type) := (X × X) × H

def loadCell (d : Cell X Λ J L P R E) :
    ∀ i, Inputs (Λ × J) L P R E i → Observed X H → Cell X Λ J L P R E
  | .l, x, y => (y.1,d.2.1,(x,d.2.2.1.2),d.2.2.2)
  | .u, x, y => (y.1,d.2.1,(d.2.2.1.1,x),d.2.2.2)
  | .r, x, y => (y.1,d.2.1,d.2.2.1,(x,d.2.2.2.2))
  | .t, x, y => (y.1,d.2.1,d.2.2.1,(d.2.2.2.1,x))
  | .m, x, y => (y.1,x,d.2.2)
  | _, _, y => (y.1,d.2)

def weighCell (f : H → L → ℚ) (g : H → P → ℚ) (h : H → R → ℚ)
    (k : H → E → ℚ) (q : H → Λ → J → ℚ) :
    ∀ i, Inputs (Λ × J) L P R E i → Observed X H → ℚ
  | .l, x, y => f y.2 x
  | .u, x, y => g y.2 x
  | .r, x, y => h y.2 x
  | .t, x, y => k y.2 x
  | .m, x, y => q y.2 x.1 x.2
  | _, _, _ => 1

variable [Fintype X] [Fintype Λ] [Fintype J] [Fintype L] [Fintype P] [Fintype R]
    [Fintype E] [Fintype H] [DecidableEq H]

def separates (O : Feature Λ J L P R E ℚ) (c : H → Λ)
    (f : H → L → ℚ) (g : H → P → ℚ) (h : H → R → ℚ)
    (k : H → E → ℚ) (q : H → Λ → J → ℚ) : Prop :=
  ∀ (b : Λ → ℚ) (i i₁ i₂ i₃ i₄ : H),
    (∑ j, ∑ p, (b j * q i j p) *
      (∑ x, ∑ y, ∑ r, ∑ s, ((f i₁ x * g i₂ y) * (h i₃ r * k i₄ s)) * O j p x y r s)) =
      if i = i₁ ∧ i = i₂ ∧ i = i₃ ∧ i = i₄ then b (c i) else 0

namespace Stage

theorem extract (s : Stage Site) (d : Cell X Λ J L P R E) (α : X → A) (ν : X → N)
    (O : Feature Λ J L P R E ℚ) (T : Λ → X → X → ℚ) (c : H → Λ)
    {f : H → L → ℚ} {g : H → P → ℚ} {h : H → R → ℚ}
    {k : H → E → ℚ} {q : H → Λ → J → ℚ} (hO : separates O c f g h k q) :
    s.value (blocks Site.ordinary (fun i => guarded α ν (T (c i)))) ≤
      s.value (letter α ν O T) := by
  have hw := s.value_many (Y := fun _ => Observed X H)
    (F := Site.Inputs (Λ × J) L P R E) (letter α ν O T)
    (loadCell d) (weighCell f g h k q)
  apply le_trans _ hw
  apply le_of_eq
  congr 1
  funext z
  let b (j : Λ) := guarded α ν (T j) (fun i => (z i).1)
  have hh := hO b (z m).2 (z l).2 (z u).2 (z r).2 (z t).2
  rw [blocks_apply (show m ∈ Site.ordinary by decide),Site.sum_inputs,Fintype.sum_prod_type]
  have he : (∀ i ∈ Site.ordinary, (z i).2 = (z m).2) ↔
      (z m).2 = (z l).2 ∧ (z m).2 = (z u).2 ∧ (z m).2 = (z r).2 ∧ (z m).2 = (z t).2 := by
    simp only [Site.ordinary,mem_insert,mem_singleton]
    constructor
    · intro H
      exact ⟨(H l (by simp)).symm,(H u (by simp)).symm,(H r (by simp)).symm,(H t (by simp)).symm⟩
    · rintro ⟨h₁,h₂,h₃,h₄⟩ i (rfl|rfl|rfl|rfl|rfl) <;> first | rfl | symm; assumption
  simp only [he]
  apply hh.symm.trans
  refine sum_congr rfl fun j _ => sum_congr rfl fun p _ => ?_
  simp only [mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun r' _ =>
    sum_congr rfl fun e _ => ?_
  rw [Site.prod_sites]
  simp only [b,guarded,letter,loadCell,weighCell,Site.bundle,mul_one,one_mul]
  ac_rfl

theorem lower_blocks [Nonempty H] (s : Stage Site) (d : Cell X Λ J L P R E)
    (α : X → A) (ν : X → N) (O : Feature Λ J L P R E ℤ) (T : Λ → X → X → ℤ)
    (c : H → Λ)
    {f : H → L → ℚ} {g : H → P → ℚ} {h : H → R → ℚ}
    {k : H → E → ℚ} {q : H → Λ → J → ℚ}
    (hO : separates (fun i j b p r e => (O i j b p r e : ℚ)) c f g h k q)
    {lo : ℝ} (hl : ∀ j, T j ≠ 0 ∧ lo ≤ s.cost (guarded α ν (T j))) :
    lo + Flat.Vleft (fun i : Site.ordinary => s.y i) * log (Fintype.card H) ≤
      s.cost (letter α ν O T) := by
  have he := s.extract d α ν _ (fun j y x => (T j y x : ℚ)) c hO
  rw [← value_extend,extend_letter]
  apply le_trans _ he
  apply value_blocks ⟨m,by decide⟩
  intro i
  rw [← extend_guarded,value_extend]
  exact ⟨fun hz => guarded_ne α ν (hl (c i)).1 (extend_eq_zero.mp hz),(hl (c i)).2⟩

end Stage

namespace Site
variable {P' Q : Type} [Nonempty X] [DecidableEq X] [Fintype A] [Fintype N]
    [Fintype P'] [Fintype Q] [DecidableEq P'] [DecidableEq Q] [Nonempty H]

theorem letter_lower (C : LiouvilleFlatCertificate) {G : ℝ} (hG : 0 ≤ G) (τ : ℝ)
    (d : Cell X Λ J L P R E) (a₁ : X ≃ A × P') (a₂ : X ≃ N × Q)
    (O : Feature Λ J L P R E ℤ) (T : Λ → X → X → ℤ) (c : H → Λ)
    {f : H → L → ℚ} {g : H → P → ℚ} {h : H → R → ℚ}
    {k : H → E → ℚ} {q : H → Λ → J → ℚ}
    (hO : separates (fun i j b p r e => (O i j b p r e : ℚ)) c f g h k q)
    (hinv : ∀ j, ∃ D : X → X → ℚ, ∀ x' x,
      (∑ y, D x' y * T j y x) = if x' = x then 1 else 0) :
    2*(log (Fintype.card A) + log (Fintype.card X) + G*log (Fintype.card N)) -
      maskPrice G τ X A N + width G τ Site.ordinary * log (Fintype.card H) ≤
    (stage C G τ).cost (letter (fun x => (a₁ x).1) (fun x => (a₂ x).1) O T) := by
  refine Stage.lower_blocks (stage C G τ) d (fun x => (a₁ x).1) (fun x => (a₂ x).1)
    O T c hO (lo := 2*(log (Fintype.card A) + log (Fintype.card X) +
    G*log (Fintype.card N)) - maskPrice G τ X A N) ?_
  intro j
  obtain ⟨D,hD⟩ := hinv j
  refine ⟨?_,mask_lower C hG τ a₁ a₂ (T j) D hD⟩
  intro hz
  let x₀ : X := Classical.arbitrary _
  have hh := hD x₀ x₀
  simp [hz] at hh

end Site
end Singmaster.Arithmetic
