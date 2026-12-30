module

public import Bridge.Routing

/-!
# Masked matrix entries

The end sites may store representatives for the two mask symbols. The
coefficients depend only on their symbols. Wires for the complementary
indices recover the whole matrix at the two outer sites.
-/

@[expose] public section
open ArithmeticProofFramework Finset Real
noncomputable section
namespace Singmaster.Arithmetic

variable {X Y A N P Q R : Type} [DecidableEq A] [DecidableEq N]

open Site

def guarded [Zero R] (α : X → A) (ν : Y → N) (T : Y → X → R) :
    Arr (fun _ : Site => X × Y) R :=
  fun z => if α (z a).1 = α (z l).1 ∧ ν (z m).2 = ν (z t).2 then
    T (z m).2 (z l).1 else 0

@[simp] theorem extend_guarded (α : X → A) (ν : Y → N) (T : Y → X → ℤ) :
    extend (guarded α ν T) = guarded α ν (fun y x => (T y x : ℚ)) := by
  funext z
  simp [guarded,extend]

theorem guarded_ne [Zero R] (α : X → A) (ν : Y → N) {T : Y → X → R}
    (h : T ≠ 0) : guarded α ν T ≠ 0 := by
  obtain ⟨y,hy⟩ := Function.ne_iff.mp h
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hy
  exact Function.ne_iff.mpr ⟨fun _ => (x,y),by simpa [guarded] using hx⟩

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [DecidableEq X] [DecidableEq Y] [Fintype A] [Fintype N]
    [DecidableEq P] [DecidableEq Q] [Fintype P] [Fintype Q]

namespace Stage
variable (s : Stage Site)

omit [DecidableEq X] [DecidableEq Y] in
theorem value_guards (α : X → A) (ν : Y → N) (T : Y → X → ℚ) :
    s.value (guarded α ν T) ≤
      dist (s.y a) (s.y l) * log (Fintype.card A) +
        s.value (X := fun _ : Site => X × Y) (fun z => T (z m).2 (z l).1) +
      dist (s.y m) (s.y t) * log (Fintype.card N) := by
  have : Nonempty A := Nonempty.map α inferInstance
  have : Nonempty N := Nonempty.map ν inferInstance
  let U : Arr (fun _ : Site => X × Y) ℚ := fun z => if α (z a).1 = α (z l).1 then 1 else 0
  let V : Arr (fun _ : Site => X × Y) ℚ := fun z => if ν (z m).2 = ν (z t).2 then 1 else 0
  let M : Arr (fun _ : Site => X × Y) ℚ := fun z => T (z m).2 (z l).1
  have he : guarded α ν T = U*M*V := by
    funext z
    simp [guarded,U,V,M,ite_and]
    split_ifs <;> rfl
  rw [he]
  have hl : s.value U ≤ dist (s.y a) (s.y l) * log (Fintype.card A) :=
    s.value_guard (X := fun _ => X × Y) a l (fun z => α z.1) (fun z => α z.1)
  have hr : s.value V ≤ dist (s.y m) (s.y t) * log (Fintype.card N) :=
    s.value_guard (X := fun _ => X × Y) m t (fun z => ν z.2) (fun z => ν z.2)
  exact (s.value_hadamard _ _).trans (add_le_add
    ((s.value_hadamard _ _).trans (add_le_add hl le_rfl)) hr)

omit [DecidableEq Y] in
theorem guarded_upper (α : X → A) (ν : Y → N) (T : Y → X → ℚ) :
    s.value (guarded α ν T) ≤ dist (s.y a) (s.y l) * log (Fintype.card A) +
      dist (s.y l) (s.y m) * log (Fintype.card X) +
      dist (s.y m) (s.y t) * log (Fintype.card N) :=
  (s.value_guards α ν T).trans (add_le_add (add_le_add le_rfl
    (s.value_matrix (X := fun _ => X × Y) l m Prod.fst (fun i z => T z.2 i))) le_rfl)

theorem reconstruct (T : Y → X → ℚ) :
    s.value (X := fun _ => X × Y) (fun z => T (z t).2 (z a).1) ≤
      s.value (guarded id id T) := by
  let C : Arr (fun _ : Site => X × Y) ℚ :=
    fun z => if (z m).2 = (z t).2 then T (z m).2 (z a).1 else 0
  have h₁ : s.value C ≤ s.value (guarded id id T) := by
    apply le_trans _ (s.sum_at l (guarded id id T) (fun _ => id)
      (fun x z => (x,z.2)) (fun _ _ => 1))
    apply le_of_eq
    congr 1
    funext z
    simp [guarded,C,ite_and]
  apply le_trans _ h₁
  apply le_trans _ (s.sum_at m C (fun _ => id)
    (fun y z => (z.1,y)) (fun _ _ => 1))
  apply le_of_eq
  congr 1
  funext z
  simp [C]

omit [DecidableEq Y] [Nonempty X] in
theorem value_invert (T : Y → X → ℚ) (D : X → Y → ℚ)
    (hinv : ∀ x' x, (∑ y, D x' y * T y x) = if x' = x then 1 else 0) :
    dist (s.y a) (s.y t) * log (Fintype.card X) ≤
      s.value (X := fun _ => X × Y) (fun z => T (z t).2 (z a).1) := by
  rw [dist_comm, ← s.value_wire]
  let y₀ : Y := Classical.arbitrary _
  apply le_trans _ (s.sum_at (Y := X) t (fun z => T (z t).2 (z a).1)
    (fun _ x => (x,y₀)) (fun y x => (x,y)) (fun y x => D x y))
  apply le_of_eq
  congr 1
  funext z
  simp [hinv]

omit [Fintype A] [Fintype N] in
theorem guarded_lower (α : X → A) (ν : Y → N) (g : X → P) (h : Y → Q)
    (hg : Function.Injective fun x => (α x,g x))
    (hh : Function.Injective fun y => (ν y,h y))
    (T : Y → X → ℚ) (D : X → Y → ℚ)
    (hinv : ∀ x' x, (∑ y, D x' y * T y x) = if x' = x then 1 else 0) :
    dist (s.y a) (s.y t) * log (Fintype.card X) ≤ s.value (guarded α ν T)
      + (dist (s.y a) (s.y l) * log (Fintype.card P)
      + dist (s.y m) (s.y t) * log (Fintype.card Q)) := by
  have he : guarded id id T = guarded α ν T * guarded g h (fun _ _ => 1) := by
    funext z
    have h₁ : (z a).1 = (z l).1 ↔ α (z a).1 = α (z l).1 ∧ g (z a).1 = g (z l).1 :=
      by rw [← hg.eq_iff, Prod.mk.injEq]
    have h₂ : (z m).2 = (z t).2 ↔ ν (z m).2 = ν (z t).2 ∧ h (z m).2 = h (z t).2 :=
      by rw [← hh.eq_iff, Prod.mk.injEq]
    simp only [guarded,id,Pi.mul_apply,h₁,h₂]
    split_ifs <;> simp_all
  have hb := s.value_guards g h (fun _ _ => (1:ℚ))
  change s.value _ ≤ _ + s.value (1 : Arr (fun _ : Site => X × Y) ℚ) + _ at hb
  rw [s.value_const a,add_zero] at hb
  have hr := (s.value_invert T D hinv).trans (s.reconstruct T)
  rw [he] at hr
  exact hr.trans ((s.value_hadamard _ _).trans (add_le_add le_rfl hb))

end Stage

namespace Site

def maskPrice (G τ : ℝ) (X A N : Type) [Fintype X] [Fintype A] [Fintype N] :=
  √(1+τ^2) * log (Fintype.card A) + log (Fintype.card X) +
    √(G^2+τ^2) * log (Fintype.card N)

theorem mask_upper (C : LiouvilleFlatCertificate) (G τ : ℝ)
    (α : X → A) (ν : X → N) (T : X → X → ℤ) :
    (stage C G τ).cost (guarded α ν T) ≤ maskPrice G τ X A N := by
  rw [← Stage.value_extend,extend_guarded]
  apply ((stage C G τ).guarded_upper α ν _).trans
  simp only [stage,maskPrice,al,mt,lm,one_mul,le_refl]

omit [DecidableEq A] [DecidableEq X] [DecidableEq P] in
theorem log_split (e : X ≃ A × P) :
    log (Fintype.card X) = log (Fintype.card A) + log (Fintype.card P) := by
  have : Nonempty A := Nonempty.map (fun x => (e x).1) inferInstance
  have : Nonempty P := Nonempty.map (fun x => (e x).2) inferInstance
  rw [Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]

theorem mask_lower (C : LiouvilleFlatCertificate) {G : ℝ} (hG : 0 ≤ G) (τ : ℝ)
    (e : X ≃ A × P) (f : X ≃ N × Q) (T : X → X → ℤ) (D : X → X → ℚ)
    (hinv : ∀ x' x, (∑ y, D x' y * T y x) = if x' = x then 1 else 0) :
    2*(log (Fintype.card A) + log (Fintype.card X) + G*log (Fintype.card N)) -
      maskPrice G τ X A N ≤
    (stage C G τ).cost (guarded (fun x => (e x).1) (fun x => (f x).1) T) := by
  let α (x : X) := (e x).1
  let ν (x : X) := (f x).1
  have hl := (stage C G 0).guarded_lower α ν (fun x => (e x).2) (fun x => (f x).2)
    e.injective f.injective (fun y x => (T y x : ℚ)) D hinv
  have haux : (stage C G 0).value (guarded α ν (fun y x => (T y x : ℚ))) =
      (stage C G 0).cost (guarded α ν T) := by rw [← extend_guarded,Stage.value_extend]
  rw [haux] at hl
  change dist (y G 0 a) (y G 0 t) * _ ≤ _ +
    (dist (y G 0 a) (y G 0 l)*_ + dist (y G 0 m) (y G 0 t)*_) at hl
  simp only [at_dist hG,al,mt,zero_pow (by decide : 2 ≠ 0),add_zero,sqrt_one,sqrt_sq hG,one_mul] at hl
  have h₀ : log (Fintype.card A) + log (Fintype.card X) + G*log (Fintype.card N) ≤
      (stage C G 0).cost (guarded α ν T) := by
    linarith only [hl, log_split e, congrArg (G * ·) (log_split f)]
  have hm := cost_midpoint C (guarded α ν T) G τ
  have hr := mask_upper C G (-τ) α ν T
  rw [show maskPrice G (-τ) X A N = maskPrice G τ X A N by simp [maskPrice]] at hr
  change _ ≤ (stage C G τ).cost (guarded α ν T)
  linarith only [h₀,hm,hr]

end Site
end Singmaster.Arithmetic
