module

public import Pascal.Rectangle.Stack
public import Pascal.Rectangle.Costs
public import Pascal.Products.SiteExpense

/-!
# Evaluating a letter from the six local fields

At the two outer sites one may use representatives of the mask
symbols. The guard tests only the symbols, so the choice of each
representative is immaterial.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Rectangle

open Products

variable {σ I R S Λ J L E : Type} [Fintype σ] [DecidableEq R] [DecidableEq S]

abbrev Cell (σ I Λ J L E : Type) := SiteLetter (σ → I) Λ J L E

def labelBy {Γ : Type} (f : Λ → Γ) (v : Cell σ I Λ J L E) : Cell σ I Γ J L E :=
  (v.1,(f v.2.1.1,v.2.1.2),v.2.2)

def fieldValue (input : I → R) (output : I → S) (F : Cuts.Features ℤ Λ J L L L E)
    (Z : Λ → σ → Matrix I I ℤ) (α x y ν : σ → I) (l : Λ) (j : J) (a b r : L) (s : E) :
    ℤ :=
  F l j a b r s *
    if input ∘ α = input ∘ x ∧ output ∘ y = output ∘ ν then Packet.wireNum Z l y x else 0

def cellValue (input : I → R) (output : I → S) (F : Cuts.Features ℤ Λ J L L L E)
    (Z : Λ → σ → Matrix I I ℤ) (a u l m r t : Cell σ I Λ J L E) :=
  fieldValue input output F Z a.1.1 l.1.1 m.1.2 t.1.2 m.2.1.1 m.2.1.2
    l.2.2.1.1 u.2.2.1.2 r.2.2.2.1 t.2.2.2.2

variable (input : I → R) (output : I → S) (F : Cuts.Features ℤ Λ J L L L E)
    (Z : Λ → σ → Matrix I I ℤ)

theorem fieldValue_eq (α x y ν : σ → I) (l : Λ) (j : J) (a b r : L) (s : E) :
    fieldValue input output F Z α x y ν l j a b r s =
      masked input output F Z (input ∘ α) (x,a) b (l,j,y) r (output ∘ ν,s) := by
  unfold fieldValue masked
  simp only [eq_comm (a := output ∘ y) (b := output ∘ ν), mul_ite, mul_zero]

theorem cellValue_eq (a u l m r t : Cell σ I Λ J L E) :
    cellValue input output F Z a u l m r t =
      masked input output F Z (input ∘ a.1.1) (l.1.1,l.2.2.1.1) u.2.2.1.2
        (m.2.1.1,m.2.1.2,m.1.2) r.2.2.2.1 (output ∘ t.1.2,t.2.2.2.2) :=
  fieldValue_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _


variable {input output F Z} {F' : Cuts.Features ℤ Λ J L L L E}
    {Z' : Λ → σ → Matrix I I ℤ} {q : ℕ}

theorem cellValue_ne (h : masked input output F Z ≠ 0) :
    ∃ z, cellValue input output F Z z z z z z z ≠ 0 := by
  obtain ⟨α,h⟩ := Function.ne_iff.mp h
  obtain ⟨⟨x,a⟩,h⟩ := Function.ne_iff.mp h
  obtain ⟨b,h⟩ := Function.ne_iff.mp h
  obtain ⟨⟨l,j,y⟩,h⟩ := Function.ne_iff.mp h
  obtain ⟨r,h⟩ := Function.ne_iff.mp h
  obtain ⟨⟨ν,s⟩,h⟩ := Function.ne_iff.mp h
  refine ⟨((x,y),(l,j),(a,b),(r,s)), ?_⟩
  by_cases hh : α = input ∘ x ∧ ν = output ∘ y
  · obtain ⟨rfl,rfl⟩ := hh
    rwa [cellValue_eq]
  · exact False.elim (h (ite_eq_right hh))

theorem Bounded.cell {B : ℕ} (h : Bounded (masked input output F Z) B)
    (a u l m r t : Cell σ I Λ J L E) :
    |(cellValue input output F Z a u l m r t : ℝ)| ≤ Real.exp (Real.log B) := by
  rw [cellValue_eq]
  exact h.small _ _ _ _ _ _

theorem Modulo.cell (h : Modulo q (masked input output F Z) (masked input output F' Z'))
    (a u l m r t : Cell σ I Λ J L E) :
    (cellValue input output F Z a u l m r t : ZMod q) =
      (cellValue input output F' Z' a u l m r t : ZMod q) := by
  rw [cellValue_eq,cellValue_eq]
  exact h.cast _ _ _ _ _ _


def probeAt (t : Cell σ I Λ J L E) (s : E) : Cell σ I Λ J L E :=
  (t.1,t.2.1,t.2.2.1,t.2.2.2.1,s)

section Local

variable {A B K : Type} [Field K] [Fintype A] [Fintype E]
  (input : I → R) (output : I → S)
  (U : (σ → R) → A → B → K)
  (D : (σ → S) → Matrix (B × E) (A × E) K)
  (F : Cuts.Features ℤ Λ J L L L E) (Z : Λ → σ → Matrix I I ℤ)
  (X : ErrorArray σ I I Λ J L E B A K)
  (a u l m r t : Cell σ I Λ J L E) (i j : B)

def cellTest :=
  ∑ d, ∑ s, U (input ∘ a.1.1) d i * D (output ∘ t.1.2) (j,t.2.2.2.2) (d,s) *
    (cellValue input output F Z a u l m r (probeAt t s) : K)

def cellError :=
  if input ∘ a.1.1 = input ∘ l.1.1 ∧ output ∘ m.1.2 = output ∘ t.1.2 then
    ∑ w : A × E, D (output ∘ t.1.2) (j,t.2.2.2.2) w *
      X ((l.1.1,l.2.2.1.1),i,u.2.2.1.2) (m.2.1.1,m.2.1.2,m.1.2) (r.2.2.2.1,w)
  else 0

theorem cellTest_eq :
    cellTest input output U D F Z a u l m r t i j =
      test U D (masked input output F Z) (input ∘ a.1.1) (l.1.1,l.2.2.1.1) u.2.2.1.2
        (m.2.1.1,m.2.1.2,m.1.2) r.2.2.2.1 (output ∘ t.1.2,t.2.2.2.2) i j := by
  simp only [cellTest, cellValue_eq, probeAt, test]

theorem cellError_eq :
    cellError input output D X a u l m r t i j =
      testError input output D X (input ∘ a.1.1) (l.1.1,l.2.2.1.1) u.2.2.1.2
        (m.2.1.1,m.2.1.2,m.1.2) r.2.2.2.1 (output ∘ t.1.2,t.2.2.2.2) i j := by
  simp only [cellError, testError, eq_comm (a := output ∘ m.1.2) (b := output ∘ t.1.2)]

end Local

end Singmaster.Rectangle

