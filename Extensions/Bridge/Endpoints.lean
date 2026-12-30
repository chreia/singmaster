module

public import Bridge.Midpoint

/-!
# Three cuts from two endpoint factorizations

The horizontal endpoint is a product of two matrices with a common
three-index tensor. The vertical endpoint uses a single matrix product.
-/

@[expose] public section

open ArithmeticProofFramework Finset
noncomputable section
namespace Singmaster.Arithmetic.Stage

variable {V I J K X L M R T H : Type} {p : ℕ} [NeZero p]
    [Fintype V] [DecidableEq V] [Fintype H]
    [Fintype I] [Fintype J] [Fintype K] [Nonempty I] [Nonempty J] [Nonempty K]
    {s : Stage V}

theorem upper_one (s : Stage V) (p : ℕ) (u : V) :
    s.Upper (X := fun _ => Unit) (fun _ => (1 : ZMod p)) 0 := by
  have : Nonempty V := ⟨u⟩
  refine upper_of_lift (T := diag Unit {u}) (by ext; simp [diag,reduce]) ?_
  intro _
  rw [cost_diag Unit (by simp)]
  simp

theorem upper_path (s : Stage V) (u z v : V)
    (A : I → H → ZMod p) (C : I → J → H → ZMod p) (B : J → H → ZMod p) :
    s.Upper (X := fun _ => H)
      (fun x => ∑ i, ∑ j, A i (x u) * C i j (x z) * B j (x v))
      (dist (s.y u) (s.y z) * Real.log (Fintype.card I)
       + dist (s.y z) (s.y v) * Real.log (Fintype.card J)) := by
  let U : Unit → Arr (fun _ : V => Unit) (ZMod p) := fun _ _ => 1
  have h : s.Upper (pin v U) 0 := (s.upper_one p u).select fun _ (_ : Unit × Unit) => ()
  have h' := h.path u z A C (fun j x _ => B j x)
  rw [zero_add] at h'
  convert h'.select (fun _ (x : H) => ((),x)) using 1
  funext x
  simp [path, U]

theorem upper_link (s : Stage V) (u v : V) (A B : I → H → ZMod p) :
    s.Upper (X := fun _ => H) (fun x => ∑ i, A i (x u) * B i (x v))
      (dist (s.y u) (s.y v) * Real.log (Fintype.card I)) := by
  simpa using s.upper_path u v v A (fun i (_ : Unit) => B i) (fun _ _ => 1)

/-- L, M, R are the top row. X, T are the bottom row. -/
abbrev Five (X L M R T : Type) := X × (((T × L) × M) × R)

def five (u l m r t : V) (Z : L × X → M → R × T → ZMod p) :
    Arr (fun _ : V => Five X L M R T) (ZMod p) :=
  fun y => Z ((y l).2.1.1.2,(y u).1) (y m).2.1.2 ((y r).2.2,(y t).2.1.1.1)

variable [Fintype X] [Fintype L] [Fintype M] [Fintype R] [Fintype T]
    {Z : L × X → M → R × T → ZMod p}

theorem horizontal (s : Stage V) (u z v : V)
    (A : L × X → I → ZMod p) (C : I → M → J → ZMod p) (B : R × T → J → ZMod p)
    (h : ∀ x m y, Z x m y = ∑ i, ∑ j, A x i * C i m j * B y j) :
    s.Upper (five u u z v v Z)
      (dist (s.y u) (s.y z) * Real.log (Fintype.card I)
       + dist (s.y z) (s.y v) * Real.log (Fintype.card J)) := by
  have h' := s.upper_path (H := Five X L M R T) u z v
    (fun i e => A (e.2.1.1.2,e.1) i) (fun i j e => C i e.2.1.2 j)
    (fun j e => B (e.2.2,e.2.1.1.1) j)
  convert h' using 1
  exact funext fun _ => h _ _ _

theorem vertical (s : Stage V) (u w : V)
    (F : X × T → K → ZMod p) (G : K → L → M → R → ZMod p)
    (h : ∀ x m y, Z x m y = ∑ i, F (x.2,y.2) i * G i x.1 m y.1) :
    s.Upper (five u w w w u Z) (dist (s.y u) (s.y w) * Real.log (Fintype.card K)) := by
  have h' := s.upper_link (H := Five X L M R T) u w
    (fun i e => F (e.1,e.2.1.1.1) i) (fun i e => G i e.2.1.1.2 e.2.1.2 e.2.2)
  convert h' using 1
  exact funext fun _ => h _ _ _

def repeated (j : ℕ) (Z : L × X → M → R × T → ZMod p) :
    (Fin j → L) × (Fin j → X) → (Fin j → M) →
    (Fin j → R) × (Fin j → T) → ZMod p :=
  fun x m y => ∏ i, Z (x.1 i,x.2 i) (m i) (y.1 i,y.2 i)

theorem power_five {u l m r t : V} {x : ℝ} {j : ℕ} :
    s.Upper (power j (five u l m r t Z)) x ↔
    s.Upper (five u l m r t (repeated j Z)) x := by
  constructor
  · exact fun h => h.select fun _ (e : Five (Fin j → X) (Fin j → L)
      (Fin j → M) (Fin j → R) (Fin j → T)) i =>
      (e.1 i, (((e.2.1.1.1 i,e.2.1.1.2 i),e.2.1.2 i),e.2.2 i))
  · exact fun h => h.select fun _ (e : Fin j → Five X L M R T) =>
      (fun i => (e i).1, (((fun i => (e i).2.1.1.1,fun i => (e i).2.1.1.2),
        fun i => (e i).2.1.2), fun i => (e i).2.2))

/-- A rectangle specified by its vertices and its two collapsed images.
The four midpoint conditions are the only metric assumptions needed. -/
structure Frame (s : Stage V) where
  u : V
  z : V
  v : V
  w : V
  l : V
  m : V
  r : V
  t : V
  ht : s.Half v t u
  hl : s.Half u l w
  hm : s.Half z m w
  hr : s.Half v r w

namespace Frame

variable (f : Frame s) [Nonempty T] [Nonempty L] [Nonempty M] [Nonempty R]
    {W U x y : ℝ}

def error (W U : ℝ) (n : ℕ) := 2 * W + 3 * (3 * W * (1+n) + 2 * W * U)

theorem interpolate {n : ℕ} (hh : s.Upper (five f.u f.u f.z f.v f.v Z) x)
    (hv : s.Upper (five f.u f.w f.w f.w f.u Z) y)
    (hg : Flat.Vleft s.y ≤ W) (hw : 0 < W)
    (hl : Real.log (Fintype.card L) ≤ 2^n * U)
    (hm : Real.log (Fintype.card M) ≤ 2^n * U)
    (hr : Real.log (Fintype.card R) ≤ 2^n * U) :
    s.Upper (five f.u f.l f.m f.r f.t Z) ((x+y)/2 + error W U n) := by
  let B (q : ((T × L) × M) × R) (y : V → X) :=
    Z (q.1.1.2,y f.u) q.1.2 (q.2,q.1.1.1)
  have h := Interp.four p T L M R f.ht f.hl f.hm f.hr hg hw hl hm hr
    (X := fun _ => X) B (x := x) (y := y) hh hv
  apply h.mono
  unfold error
  exact le_of_eq (by ring)

private theorem log_energy {Q : Type} [Fintype Q] {j n : ℕ} (hj : j ≤ 2^n)
    (hq : Real.log (Fintype.card Q) ≤ U) :
    Real.log (Fintype.card (Fin j → Q)) ≤ 2^n * U := by
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  exact mul_le_mul (by exact_mod_cast hj) hq (Real.log_natCast_nonneg _) (by positivity)

/-- Only the upper triple of indices has a dimension hypothesis. -/
theorem interpolate_power {n j : ℕ} (hj : 0 < j) (hjn : j ≤ 2^n)
    (hh : s.Upper (five f.u f.u f.z f.v f.v Z) x)
    (hv : s.Upper (five f.u f.w f.w f.w f.u Z) y)
    (hg : Flat.Vleft s.y ≤ W) (hw : 0 < W)
    (hl : Real.log (Fintype.card L) ≤ U)
    (hm : Real.log (Fintype.card M) ≤ U)
    (hr : Real.log (Fintype.card R) ≤ U) :
    s.Upper (power j (five f.u f.l f.m f.r f.t Z)) (j*((x+y)/2) + error W U n) := by
  apply power_five.mpr
  have h₁ := power_five.mp (hh.pow hj.ne')
  have h₂ := power_five.mp (hv.pow hj.ne')
  rw [mul_div_assoc', mul_add]
  exact f.interpolate h₁ h₂ hg hw (log_energy hjn hl) (log_energy hjn hm) (log_energy hjn hr)

theorem from_factors {n j : ℕ} (hj : 0 < j) (hjn : j ≤ 2^n)
    (A : L × X → I → ZMod p) (C : I → M → J → ZMod p) (B : R × T → J → ZMod p)
    (hh : ∀ x m y, Z x m y = ∑ i, ∑ k, A x i * C i m k * B y k)
    (F : X × T → K → ZMod p) (G : K → L → M → R → ZMod p)
    (hv : ∀ x m y, Z x m y = ∑ i, F (x.2,y.2) i * G i x.1 m y.1)
    (hg : Flat.Vleft s.y ≤ W) (hw : 0 < W)
    (hl : Real.log (Fintype.card L) ≤ U)
    (hm : Real.log (Fintype.card M) ≤ U)
    (hr : Real.log (Fintype.card R) ≤ U) :
    s.Upper (power j (five f.u f.l f.m f.r f.t Z))
      (j*((dist (s.y f.u) (s.y f.z) * Real.log (Fintype.card I)
         + dist (s.y f.z) (s.y f.v) * Real.log (Fintype.card J)
         + dist (s.y f.u) (s.y f.w) * Real.log (Fintype.card K))/2) + error W U n) :=
  f.interpolate_power hj hjn (horizontal s _ _ _ A C B hh) (vertical s _ _ F G hv) hg hw hl hm hr

end Frame
end Singmaster.Arithmetic.Stage
