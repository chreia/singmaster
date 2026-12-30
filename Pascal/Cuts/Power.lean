module

public import Pascal.Cuts.Three

/-!
# Endpoint factors for arbitrary finite powers

The five vertices are kept separate under taking powers. Each intermediate
dimension is raised to the power with no rank equality assumption.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Cuts

variable {K Λ J L P R S X I Y V : Type*} [Field K]

abbrev LeftPower (n : ℕ) (X L I P : Type*) := (Fin n → X × L) × (Fin n → I × P)
abbrev MiddlePower (n : ℕ) (Λ J Y : Type*) := Fin n → Middle Λ J Y
abbrev RightPower (n : ℕ) (R V S : Type*) := (Fin n → R) × (Fin n → V × S)
abbrev BottomPower (n : ℕ) (I P V S : Type*) := (Fin n → I × P) × (Fin n → V × S)
abbrev TopPower (n : ℕ) (Λ X L J Y R : Type*) :=
  (Fin n → X × L) × MiddlePower n Λ J Y × (Fin n → R)

def power (Z : Left X L I P → Middle Λ J Y → Right R V S → K) (n : ℕ)
    (x : LeftPower n X L I P) (m : MiddlePower n Λ J Y) (y : RightPower n R V S) :=
  ∏ a, Z (x.1 a,x.2 a) (m a) (y.1 a,y.2 a)

namespace ThreeCuts

variable {Z : Left X L I P → Middle Λ J Y → Right R V S → K}
  {r₁ r₂ r₃ : ℕ} (h : ThreeCuts Z r₁ r₂ r₃)
include h

theorem first_power (n : ℕ) :
    RankLE (fun x (q : MiddlePower n Λ J Y × RightPower n R V S) => power Z n x q.1 q.2)
      (r₁ ^ n) := by
  have hh := RankLE.prod fun a : Fin n => h.first_le.pull
    (fun x : LeftPower n X L I P => (x.1 a,x.2 a))
    (fun q : MiddlePower n Λ J Y × RightPower n R V S => (q.1 a,q.2.1 a,q.2.2 a))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hh
  exact hh

theorem second_power (n : ℕ) :
    RankLE (fun y (q : MiddlePower n Λ J Y × LeftPower n X L I P) => power Z n q.2 q.1 y)
      (r₂ ^ n) := by
  have hh := RankLE.prod fun a : Fin n => h.second_le.pull
    (fun y : RightPower n R V S => (y.1 a,y.2 a))
    (fun q : MiddlePower n Λ J Y × LeftPower n X L I P => (q.1 a,q.2.1 a,q.2.2 a))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hh
  exact hh

theorem third_power (n : ℕ) :
    RankLE (fun (w : BottomPower n I P V S) (q : TopPower n Λ X L J Y R) =>
      power Z n (q.1,w.1) q.2.1 (q.2.2,w.2)) (r₃ ^ n) := by
  have hh := RankLE.prod fun a : Fin n => h.third_le.pull
    (fun w : BottomPower n I P V S => (w.1 a,w.2 a))
    (fun q : TopPower n Λ X L J Y R =>
      ((q.2.1 a).1,q.1 a,(q.2.1 a).2,q.2.2 a))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hh
  exact hh

theorem power_factors (n : ℕ) :
    ∃ (B : LeftPower n X L I P → Fin (r₁^n) → K)
      (H : Fin (r₁^n) → MiddlePower n Λ J Y → Fin (r₂^n) → K)
      (C : RightPower n R V S → Fin (r₂^n) → K)
      (D : BottomPower n I P V S → Fin (r₃^n) → K)
      (E : Fin (r₃^n) → TopPower n Λ X L J Y R → K),
      (∀ x m y, power Z n x m y = ∑ i, ∑ j, B x i * H i m j * C y j) ∧
      (∀ x m y, power Z n x m y = ∑ i, D (x.2,y.2) i * E i (x.1,m,y.1)) := by
  obtain ⟨B,H,C,h₁⟩ :=
    RankLE.simultaneous (Z := power Z n) (h.first_power n) (h.second_power n)
  obtain ⟨D,E,h₂⟩ := h.third_power n
  exact ⟨B,H,C,D,E,h₁,fun x m y => h₂ (x.2,y.2) (x.1,m,y.1)⟩

end ThreeCuts

end Singmaster.Cuts

