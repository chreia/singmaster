module

public import Pascal.Graph.Ambient
public import Pascal.Elimination.Main
public import Pascal.Pair.Prefix

/-!
# Two budgets for the polynomial pair

The two input bases have a joint weight. All other coordinates have
individual bounds proportional to their widths. Only the joint weight
has to be small on the first representative of the jets.
-/

@[expose] public section

namespace Singmaster.Pair

open Singmaster.Contact Singmaster.Graph Slot MvPolynomial

variable {K : Type*} [CommRing K] {p m n d e A B U V : ℕ}
    {F G : Jet K}

/-- A row degree in unscaled units, and a bound for the remaining slots. -/
structure Size (p m n d B : ℕ) (F : Jet K) : Prop where
  row : ∀ i ∈ F.support, i (.inl x) * n + i (.inl y) * m ≤ d
  side : ∀ s : Increment, s ≠ .inl x → s ≠ .inl y → F.degreeOf s ≤ B * width p m n s

namespace Size

theorem mono (h : Size p m n d B F) (hd : d ≤ e) (hB : B ≤ V) : Size p m n e V F :=
  ⟨fun i hi => (h.row i hi).trans hd,
   fun s hx hy => (h.side s hx hy).trans (Nat.mul_le_mul_right _ hB)⟩

theorem const (p m n : ℕ) (k : K) : Size p m n 0 0 (C k) := by
  constructor
  · intro i hi
    have he : i = 0 := Finset.mem_singleton.mp (support_monomial_subset (s := 0) (a := k) hi)
    simp [he]
  · simp

theorem zero : Size p m n d B (0 : Jet K) := by
  constructor <;> simp

theorem plus (h : Size p m n d B F) (h' : Size p m n d B G) : Size p m n d B (F+G) :=
  ⟨fun i hi => (Finset.mem_union.mp (support_add hi)).elim (h.row i) (h'.row i),
   fun s hx hy => (degreeOf_add_le s F G).trans (max_le (h.side s hx hy) (h'.side s hx hy))⟩

theorem neg (h : Size p m n d B F) : Size p m n d B (-F) := by
  refine ⟨fun i hi => h.row i (by rwa [support_neg] at hi), ?_⟩
  intro s hx hy
  rw [degreeOf_eq_sup, support_neg, ← degreeOf_eq_sup]
  exact h.side s hx hy

theorem minus (h : Size p m n d B F) (h' : Size p m n d B G) : Size p m n d B (F-G) := by
  rw [sub_eq_add_neg]
  exact h.plus h'.neg

theorem times (h : Size p m n d B F) (h' : Size p m n e V G) : Size p m n (d+e) (B+V) (F*G) := by
  constructor
  · intro i hi
    obtain ⟨j,hj,k,hk,rfl⟩ := Finset.mem_add.mp (support_mul F G hi)
    simp only [Finsupp.add_apply, add_mul]
    have := Nat.add_le_add (h.row j hj) (h'.row k hk)
    omega
  · intro s hx hy
    rw [Nat.add_mul]
    exact (degreeOf_mul_le s F G).trans (Nat.add_le_add (h.side s hx hy) (h'.side s hx hy))

theorem power (h : Size p m n d B F) (r : ℕ) : Size p m n (r*d) (r*B) (F^r) := by
  induction r with
  | zero => simpa using const p m n (1 : K)
  | succ r ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact ih.times h

theorem product (M : ℕ) (h : Size p m n d B F) :
    Size p m n (M*d) (M*B) (Products.P M F) := by
  induction M with
  | zero => simpa [Products.P] using const p m n (1 : K)
  | succ M ih =>
    have hc := (const p m n (M : K)).mono (Nat.zero_le d) (Nat.zero_le B)
    rw [map_natCast] at hc
    rw [Products.P, Finset.prod_range_succ, ← Products.P, Nat.succ_mul, Nat.succ_mul]
    exact ih.times (h.minus hc)

theorem sum {ι : Type*} {S : Finset ι} {T : ι → Jet K}
    (h : ∀ i ∈ S, Size p m n d B (T i)) : Size p m n d B (∑ i ∈ S, T i) := by
  constructor
  · intro j hj
    obtain ⟨i,hi,hji⟩ := Finset.mem_biUnion.mp (support_sum hj)
    exact (h i hi).row j hji
  · intro s hx hy
    exact (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i hi => (h i hi).side s hx hy)

end Size

/-- Normalize the row budget so each full product has weight one. -/
def Controlled (p m n A B : ℕ) (F : Jet K) : Prop := Size p m n (A*p*m*n) B F

namespace Controlled

theorem mono (h : Controlled p m n A B F) (hA : A ≤ U) (hB : B ≤ V) :
    Controlled p m n U V F :=
  Size.mono h (by gcongr) hB

theorem const (p m n : ℕ) (k : K) : Controlled p m n 0 0 (C k) :=
  (Size.const p m n k).mono (Nat.zero_le _) le_rfl

theorem zero : Controlled p m n A B (0 : Jet K) := Size.zero

theorem plus (h : Controlled p m n A B F) (h' : Controlled p m n A B G) :
    Controlled p m n A B (F+G) := Size.plus h h'

theorem minus (h : Controlled p m n A B F) (h' : Controlled p m n A B G) :
    Controlled p m n A B (F-G) := Size.minus h h'

theorem times (h : Controlled p m n A B F) (h' : Controlled p m n U V G) :
    Controlled p m n (A+U) (B+V) (F*G) := by
  unfold Controlled
  simp only [add_mul]
  exact Size.times h h'

theorem power (h : Controlled p m n A B F) (r : ℕ) :
    Controlled p m n (r*A) (r*B) (F^r) := by
  unfold Controlled
  simp only [mul_assoc]
  simpa only [mul_assoc] using Size.power h r

theorem sum {ι : Type*} {S : Finset ι} {T : ι → Jet K}
    (h : ∀ i ∈ S, Controlled p m n A B (T i)) : Controlled p m n A B (∑ i ∈ S, T i) :=
  Size.sum h

theorem scalar (h : Controlled p m n A B F) (k : K) : Controlled p m n A B (C k * F) := by
  simpa using (const p m n k).times h

theorem of_width (h : ∀ s, F.degreeOf s ≤ B * width p m n s) :
    Controlled p m n (B+B) B F := by
  refine ⟨?_, fun s _ _ => h s⟩
  intro i hi
  have hx := (monomial_le_degreeOf (.inl x) hi).trans (h _)
  have hy := (monomial_le_degreeOf (.inl y) hi).trans (h _)
  rw [(width_cases p m n).1] at hx
  rw [(width_cases p m n).2.1] at hy
  exact (Nat.add_le_add (Nat.mul_le_mul_right n hx) (Nat.mul_le_mul_right m hy)).trans_eq (by ring)

theorem to_width (h : Controlled p m n A B F) (hm : 0 < m) (hn : 0 < n)
    (ha : A ≤ d) (hb : B ≤ d) (s : Increment) : F.degreeOf s ≤ d * width p m n s := by
  have h' : Size p m n (d*p*m*n) d F := h.mono ha hb
  by_cases hx : s = .inl x
  · subst s
    rw [(width_cases p m n).1]
    apply degreeOf_le_iff.mpr
    intro i hi
    exact Nat.le_of_mul_le_mul_right
      ((Nat.le_add_right _ _).trans ((h'.row i hi).trans_eq (by ring))) hn
  by_cases hy : s = .inl y
  · subst s
    rw [(width_cases p m n).2.1]
    apply degreeOf_le_iff.mpr
    intro i hi
    exact Nat.le_of_mul_le_mul_right
      ((Nat.le_add_left _ _).trans ((h'.row i hi).trans_eq (by ring))) hm
  exact h'.side s hx hy

end Controlled

end Singmaster.Pair
