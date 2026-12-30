module

public import Bridge.Factor
public import Bridge.Tables

/-!
# Simultaneous midpoint interpolation

Each moving symbol can be read from its own site. The statement permits
arbitrary stationary symbols. The first moving symbol can have any size.
-/

@[expose] public section

open ArithmeticProofFramework Finset
noncomputable section
namespace Singmaster.Arithmetic.Stage

variable {V R X₀ Q I J M : Type} {X : V → Type} {p : ℕ} [NeZero p] [Fintype V]
    [DecidableEq V] [∀ v, Fintype (X v)] [Fintype Q] [Nonempty Q]
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype M] [Nonempty M]
    {s : Stage V} {T : Q → Arr X (ZMod p)} {a b z : V} {x y u W : ℝ}

omit [NeZero p] in
theorem Upper.min {B : Arr X (ZMod p)} (hx : s.Upper B x) (hy : s.Upper B y) :
    s.Upper B (min x y) := by
  rcases min_choice x y with h | h <;> rw [h] <;> assumption

/-- The left summand permits both its direct endpoint matrix and
transport from the opposite endpoint. -/
theorem clip_left (ha : s.Upper (pin a T) x) (hb : s.Upper (pin b T) y)
    (A : Q → J → I → ZMod p) (B : Q → I → J → ZMod p)
    (hpp : dist (s.y a) (s.y b) * (Real.log (Fintype.card J) - Real.log (Fintype.card I))
      ≤ u + W) (hw : 0 ≤ W) :
    let S := modify a b (fun i j l r => ∑ k, B j r k * A i k l) T
    let shift := dist (s.y a) (s.y b) * Real.log (Fintype.card I) + W
    s.Upper (pin a S) (min x (y+u) + shift) ∧ s.Upper (pin b S) (y+shift) := by
  have hl := hb.factor a a A B
  rw [dist_self, zero_mul, add_zero] at hl
  rw [mul_sub] at hpp
  obtain ⟨h₁, h₂⟩ := Monomial.left_branch x y hw hpp
  exact ⟨((ha.endpoint' b _).min hl).mono h₁, (hb.endpoint a _).mono h₂⟩

theorem clip_right (ha : s.Upper (pin a T) x) (hb : s.Upper (pin b T) y)
    (C : Q → I → M → ZMod p) (D : Q → M → I → ZMod p)
    (hmm : dist (s.y a) (s.y b) * (Real.log (Fintype.card M) - Real.log (Fintype.card I))
      ≤ -u + W) (hw : 0 ≤ W) :
    let S := modify a b (fun i j l r => ∑ k, C i r k * D j k l) T
    let shift := dist (s.y a) (s.y b) * Real.log (Fintype.card I) + W
    s.Upper (pin a S) (x+shift) ∧ s.Upper (pin b S) (min y (x-u) + shift) := by
  have hr := ha.factor' b b C D
  rw [dist_self, zero_mul, add_zero, dist_comm] at hr
  rw [mul_sub] at hmm
  obtain ⟨h₁, h₂⟩ := Monomial.right_branch x y hw hmm
  exact ⟨(ha.endpoint' b _).mono h₁, ((hb.endpoint a _).min hr).mono h₂⟩

abbrev ReadAt (V L : Type) := (V → L) → L

variable {L : Type} [Fintype L] [Nonempty L] {l m r : ReadAt V L}

def place (l : ReadAt V L) (T : L → Arr X R) : Arr (fun v => X v × L) R :=
  fun y => T (l (fun v => (y v).2)) (fun v => (y v).1)

/-- Uniformity in the stationary alphabets is needed when a diagonal
is adjoined before interpolation. -/
def Interp (s : Stage V) (p : ℕ) (l m r : ReadAt V L) (E : ℝ) : Prop :=
  ∀ {X : V → Type} [∀ v, Fintype (X v)] (T : L → Arr X (ZMod p)) {x y : ℝ},
    s.Upper (place l T) x → s.Upper (place r T) y →
      s.Upper (place m T) ((x+y)/2+E)

private def swap (X L Q : Type) : ((X × L) × Q) ≃ ((X × Q) × L) where
  toFun t := ((t.1.1,t.2),t.1.2)
  invFun t := ((t.1.1,t.2),t.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {E : ℝ}

def corner (l : ReadAt V L) (a : V) (T : Q → L → Arr X R) :
    Arr (fun v => (X v × L) × Q) R := pin a fun i => place l (T i)

omit [Nonempty Q] [Nonempty L] in
theorem Interp.stationary (h : s.Interp p l m r E) (a : V) (T : Q → L → Arr X (ZMod p))
    (hx : s.Upper (corner l a T) x) (hy : s.Upper (corner r a T) y) :
    s.Upper (corner m a T) ((x+y)/2+E) := by
  have hi := h (X := fun v => X v × Q) (fun j => pin a fun i => T i j)
    (x := x) (y := y) (hx.relabel (fun v => swap (X v) Q L))
    (hy.relabel (fun v => swap (X v) Q L))
  exact hi.relabel (fun v => swap (X v) L Q)

def corners (s : Stage V) (p : ℕ) (l m r : ReadAt V L) (Q : Type) [Fintype Q]
    (a z b : V) : Monomial.TableLaw := fun A B C D x =>
  ∀ {X : V → Type} [∀ v, Fintype (X v)] (T : Q → L → Arr X (ZMod p)),
    s.Upper (corner l a T) A → s.Upper (corner l b T) B →
    s.Upper (corner r a T) C → s.Upper (corner r b T) D →
    s.Upper (corner m z T) x

omit [NeZero p] [Nonempty L] [Nonempty Q] in
theorem corners_mono : Monomial.PriceMono (s.corners p l m r Q a z b) := by
  intro A B C D x y hxy h X _ T ha hb hc hd
  exact (h T ha hb hc hd).mono hxy

omit [Nonempty L] in
theorem corners_initial (hi : s.Interp p l m r E) (hz : s.Half a z b)
    (hg : Flat.Vleft s.y ≤ W) (hw : 0 < W) (h : ℝ) :
    Monomial.Initial (s.corners p l m r Q a z b) h (E+3*W) := by
  intro A B C D _ _ X _ T ha hb hc hd
  have h₁ := hi.stationary a T ha hc
  have h₂ := hi.stationary b T hb hd
  unfold corner at h₁ h₂
  refine (h₁.midpoint h₂ hz hg hw).mono ?_
  linarith [(Monomial.rounding hw.le (le_refl W)).2]

/-- The extra endpoints introduced by a decomposition are stationary
throughout the next application of interpolation. -/
def adjust [CommRing R] (a b : V) (K : Q → Q → I → I → R) (T : Q → L → Arr X R) :
    Q → L → Arr (fun v => X v × I) R :=
  fun i j => modify a b K (fun q => T q j) i

omit [Nonempty Q] [Nonempty L] [Nonempty I] in
theorem adjust_equiv {K : Q → Q → I → I → ZMod p} {T : Q → L → Arr X (ZMod p)} :
    s.Upper (pin z (modify a b K (fun i => place l (T i)))) x ↔
    s.Upper (corner l z (adjust a b K T)) x := by
  constructor
  · exact fun h => h.relabel fun v => (swap (X v) I L).prodCongr (Equiv.refl Q)
  · exact fun h => h.relabel fun v => (swap (X v) L I).prodCongr (Equiv.refl Q)

omit [Nonempty L] in
theorem corners_split (hg : Flat.Vleft s.y ≤ W) (hw : 0 < W) :
    Monomial.Split (s.corners p l m r Q a z b)
      (dist (s.y a) (s.y b) * Real.log (Fintype.card Q)) (3*W) := by
  classical
  intro A B C D _ _ u _ hu x left right X _ T ha hb hc hd
  let d := dist (s.y a) (s.y b)
  have hdw : d ≤ W := (s.dist_le a b).trans hg
  have hd₀ : 0 ≤ d := dist_nonneg
  let e := if d = 0 then 1 else d
  have he : 0 < e := by
    unfold e
    split
    · norm_num
    · exact lt_of_le_of_ne hd₀ (Ne.symm (by assumption))
  have hq : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  have hu' : |u| ≤ e * Real.log (Fintype.card Q) := by
    refine hu.trans (mul_le_mul_of_nonneg_right ?_ hq)
    change d ≤ e
    unfold e
    split <;> linarith
  obtain ⟨I,J,M,fi,fj,fm,ni,nj,nm,di,P,F,H,K,hid,h₁,h₂⟩ :=
    Monomial.exists_kernels_signed Q (ZMod p) he hu'
  have round (c v : ℝ) (h : e * v ≤ c + e * Real.log 2) (hu₀ : |u| ≤ d * Real.log (Fintype.card Q))
      (hc : c = u ∨ c = -u) : d * v ≤ c + W := by
    by_cases hz : d = 0
    · rw [hz, zero_mul] at hu₀
      have := abs_nonpos_iff.mp hu₀
      rcases hc with rfl | rfl <;> simp [hz, this, hw.le]
    · rw [show e = d from ite_eq_right hz] at h
      linarith [(Monomial.rounding hd₀ hdw).2]
  let U (i j : Q) (l r : I) := ∑ k, F j r k * P i k l
  let V' (i j : Q) (l r : I) := ∑ k, H i r k * K j k l
  let shift := d * Real.log (Fintype.card I) + W
  have hp := round u _ h₁ hu (Or.inl rfl)
  have hn := round (-u) _ h₂ hu (Or.inr rfl)
  unfold corner at ha hb hc hd
  obtain ⟨u₁,u₂⟩ := clip_left ha hb P F hp hw.le
  obtain ⟨u₃,u₄⟩ := clip_left hc hd P F hp hw.le
  obtain ⟨v₁,v₂⟩ := clip_right ha hb H K hn hw.le
  obtain ⟨v₃,v₄⟩ := clip_right hc hd H K hn hw.le
  have hU := left shift (adjust a b U T)
    (adjust_equiv.mp u₁) (adjust_equiv.mp u₂) (adjust_equiv.mp u₃) (adjust_equiv.mp u₄)
  have hV := right shift (adjust a b V' T)
    (adjust_equiv.mp v₁) (adjust_equiv.mp v₂) (adjust_equiv.mp v₃) (adjust_equiv.mp v₄)
  have hu₁ := adjust_equiv.mpr hU
  have hv₁ := adjust_equiv.mpr hV
  change s.Upper _ (x + (d * Real.log (Fintype.card I) + W)) at hu₁ hv₁
  rw [add_comm _ W, ← add_assoc] at hu₁ hv₁
  apply (hu₁.join hv₁ hid hg hw).mono
  linarith [(Monomial.rounding hw.le (le_refl W)).2]

def together (l : ReadAt V L) (Q : Type) (a : V) : ReadAt V (L × Q) :=
  fun f => (l (fun v => (f v).1), (f a).2)

omit [Nonempty L] in
theorem Interp.adjoin (hi : s.Interp p l m r E) (Q : Type) [Fintype Q] [Nonempty Q]
    (hz : s.Half a z b) (hg : Flat.Vleft s.y ≤ W) (hw : 0 < W)
    {t : ℕ} {A : ℝ} (hQ : Real.log (Fintype.card Q) ≤ 2^t * A) :
    s.Interp p (together l Q a) (together m Q z) (together r Q b)
      (E + (3*W*(1+t) + 2*W*A)) := by
  intro X _ T x y hl hr
  let U : Q → L → Arr X (ZMod p) := fun q j => T (j,q)
  have h₁ : s.Upper (corner l a U) x := hl.relabel fun v => Equiv.prodAssoc (X v) L Q
  have h₂ : s.Upper (corner r b U) y := hr.relabel fun v => Equiv.prodAssoc (X v) L Q
  have h₁' := Upper.move (T := fun i => place l (U i)) h₁ b
  have h₂' := Upper.move (T := fun i => place r (U i)) h₂ a
  rw [dist_comm] at h₁'
  have hn := Real.log_natCast_nonneg (Fintype.card Q)
  have h := Monomial.midpoint_width (F := s.corners p l m r Q a z b)
    corners_mono (corners_initial hi hz hg hw _) (corners_split hg hw)
    (mul_nonneg dist_nonneg hn) t
    (mul_le_mul ((s.dist_le a b).trans hg) hQ hn hw.le) x y U h₁ h₁' h₂' h₂
  have h' := h.relabel fun v => (Equiv.prodAssoc (X v) L Q).symm
  rw [← add_assoc]
  exact h'

theorem Interp.one (Q : Type) [Fintype Q] [Nonempty Q] (p : ℕ) [NeZero p]
    (hz : s.Half a z b) (hg : Flat.Vleft s.y ≤ W) (hw : 0 < W) :
    s.Interp p (L := Q) (fun f => f a) (fun f => f z) (fun f => f b) (2*W) := by
  intro X _ T x y hl hr
  apply (Upper.midpoint (T := T) hl hr hz hg hw).mono
  linarith [(Monomial.rounding hw.le (le_refl W)).2]

/-- The four moving sites for the horizontal and vertical cuts.
The first site may have arbitrarily large dimension. -/
theorem Interp.four (p : ℕ) [NeZero p] (L Q I J : Type)
    [Fintype L] [Nonempty L] [Fintype Q] [Nonempty Q] [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] {a₁ z₁ b₁ a₂ z₂ b₂ a₃ z₃ b₃ a₄ z₄ b₄ : V}
    (h₁ : s.Half a₁ z₁ b₁) (h₂ : s.Half a₂ z₂ b₂)
    (h₃ : s.Half a₃ z₃ b₃) (h₄ : s.Half a₄ z₄ b₄)
    (hg : Flat.Vleft s.y ≤ W) (hw : 0 < W)
    {t : ℕ} {A : ℝ} (hq : Real.log (Fintype.card Q) ≤ 2^t * A)
    (hi : Real.log (Fintype.card I) ≤ 2^t * A)
    (hj : Real.log (Fintype.card J) ≤ 2^t * A) :
    let read (u v w z : V) := together (together (together
      (fun f : V → L => f u) Q v) I w) J z
    let e := 3*W*(1+t) + 2*W*A
    s.Interp p (read a₁ a₂ a₃ a₄) (read z₁ z₂ z₃ z₄) (read b₁ b₂ b₃ b₄) (2*W+e+e+e) :=
  Interp.adjoin (Interp.adjoin (Interp.adjoin (Interp.one L p h₁ hg hw)
    Q h₂ hg hw hq) I h₃ hg hw hi) J h₄ hg hw hj

end Singmaster.Arithmetic.Stage
