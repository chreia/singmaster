module

public import Bridge.Chain
public import Bridge.Monomial

/-!
# Factoring matrix coefficients along a pair of segments

One of the two factorizations below starts at each endpoint. Their sum
is precisely the original tensor with an independent diagonal adjoined.
-/

@[expose] public section

open Finset ArithmeticProofFramework
noncomputable section
namespace Singmaster.Arithmetic

variable {V I J Q : Type} {X : V → Type} {R : Type} [CommRing R] [Fintype Q]

def modify (a b : V) (K : Q → Q → I → I → R) (T : Q → Arr X R) :
    Q → Arr (fun v => X v × I) R :=
  fun i y => ∑ j, K i j (y a).2 (y b).2 * T j (fun v => (y v).1)

namespace Stage

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] [Nonempty Q]
    {p : ℕ} [NeZero p] {s : Stage V} {T : Q → Arr X (ZMod p)} {x : ℝ} {a b z : V}

/-- Factor through a symbol from I on the first segment and J on the second. -/
theorem Upper.factor (hb : s.Upper (pin b T) x) (a z : V)
    (A : Q → J → I → ZMod p) (B : Q → I → J → ZMod p) :
    s.Upper (pin z (modify a b (fun i j u v => ∑ k, B j v k * A i k u) T))
      (x + dist (s.y a) (s.y z) * Real.log (Fintype.card I)
         + dist (s.y z) (s.y b) * Real.log (Fintype.card J)) := by
  classical
  have h := hb.path a z (fun u (h : I × Q) => if u = h.1 then 1 else 0)
    (fun u k h => A h.2 k u) (fun k h j => B j h.1 k)
  have hh := h.relabel (fun v => Equiv.prodAssoc (X v) I Q)
  convert hh using 1
  funext y
  simp only [pin, modify, Stage.relabel, Stage.path, Equiv.prodAssoc_apply, sum_mul]
  rw [sum_comm]
  simp [ite_mul, mul_comm]

/-- With the free index at an endpoint an arbitrary coefficient matrix
can be applied at that site. -/
theorem Upper.endpoint (hb : s.Upper (pin b T) x) (a : V)
    (K : Q → Q → I → I → ZMod p) :
    s.Upper (pin b (modify a b K T))
      (x + dist (s.y a) (s.y b) * Real.log (Fintype.card I)) := by
  classical
  have h := hb.path a b (fun u (h : I × Q) => if u = h.1 then 1 else 0)
    (fun u j h => K h.2 j u h.1) (fun j _ q => if q = j then 1 else 0)
  rw [dist_self, zero_mul, add_zero] at h
  convert h.relabel (fun v => Equiv.prodAssoc (X v) I Q) using 1
  funext y
  simp [pin, modify, Stage.relabel, Stage.path, ite_mul, mul_ite]

theorem Upper.endpoint' (ha : s.Upper (pin a T) x) (b : V)
    (K : Q → Q → I → I → ZMod p) :
    s.Upper (pin a (modify a b K T))
      (x + dist (s.y a) (s.y b) * Real.log (Fintype.card I)) := by
  rw [dist_comm]
  exact ha.endpoint b (fun i j v u => K i j u v)

theorem Upper.factor' (ha : s.Upper (pin a T) x) (b z : V)
    (C : Q → I → J → ZMod p) (D : Q → J → I → ZMod p) :
    s.Upper (pin z (modify a b (fun i j u v => ∑ k, C i v k * D j k u) T))
      (x + dist (s.y b) (s.y z) * Real.log (Fintype.card I)
         + dist (s.y z) (s.y a) * Real.log (Fintype.card J)) := by
  convert ha.factor b z (fun i k v => C i v k) (fun j u k => D j k u) using 1
  funext y
  simp only [pin, modify, mul_comm]

variable [DecidableEq Q] [DecidableEq I]
  {K L : Q → Q → I → I → ZMod p}

omit [Nonempty I] [Nonempty Q] [∀ v, Fintype (X v)] [Fintype I] [NeZero p] in
theorem recombine (hk : ∀ i j u v, K i j u v + L i j u v =
    if i = j ∧ u = v then 1 else 0) (a b z : V) (T : Q → Arr X (ZMod p)) :
    (fun y : ∀ v, (X v × Q) × I =>
      (pin z (modify a b K T) + pin z (modify a b L T))
        (fun v => (((y v).1.1, (y v).2), (y v).1.2))) =
        pair (pin z T) (reduce p (diag I {a,b})) := by
  funext y
  simp only [Pi.add_apply, pin, modify, ← sum_add_distrib, ← add_mul, hk, pair, reduce, diag]
  have h : (∀ u ∈ ({a,b} : Finset V), ∀ v ∈ ({a,b} : Finset V), (y u).2 = (y v).2) ↔
      (y a).2 = (y b).2 := by
    constructor
    · exact fun h => h a (by simp) b (by simp)
    · intro h u hu v hv
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all
  rw [if_congr h rfl rfl]
  by_cases he : (y a).2 = (y b).2 <;> simp [he, ite_mul]

omit [Nonempty Q] in
theorem Upper.join {G : ℝ} (hu : s.Upper (pin z (modify a b K T))
      (x + dist (s.y a) (s.y b) * Real.log (Fintype.card I)))
    (hv : s.Upper (pin z (modify a b L T))
      (x + dist (s.y a) (s.y b) * Real.log (Fintype.card I)))
    (hk : ∀ i j u v, K i j u v + L i j u v = if i = j ∧ u = v then 1 else 0)
    (hg : Flat.Vleft s.y ≤ G) (hG : 0 < G) : s.Upper (pin z T) (x + G * Real.log 2) := by
  have : Nonempty V := ⟨a⟩
  have h := (hu.add hv hg hG).select
    (fun v (y : (X v × Q) × I) => ((y.1.1, y.2), y.1.2))
  rw [recombine hk a b z T, max_self] at h
  have hd : s.Aux (diag I {a,b}) := aux_diag I (by simp)
  apply (h.remove hd).mono
  rw [cost_wire]
  linarith

/-- A site lying halfway between two others. -/
structure Half (s : Stage V) (a z b : V) : Prop where
  left : dist (s.y a) (s.y z) = dist (s.y a) (s.y b) / 2
  right : dist (s.y z) (s.y b) = dist (s.y a) (s.y b) / 2

theorem dist_le (s : Stage V) (a b : V) : dist (s.y a) (s.y b) ≤ Flat.Vleft s.y := by
  have : Nonempty V := ⟨a⟩
  have h := s.C.F.toTensorValuation.insertSubsetIffLe s.y a b
  rwa [TensorValuation.d, s.C.F.vleftIdentity, FlatRealization.vleftEqDist,
    s.C.F.vleftIdentity] at h

omit [DecidableEq Q] in
theorem Upper.trim {y : ℝ} (ha : s.Upper (pin a T) x) (hb : s.Upper (pin b T) y) :
    ∃ x' y', s.Upper (pin a T) x' ∧ s.Upper (pin b T) y' ∧
      x' ≤ x ∧ y' ≤ y ∧ |x'-y'| ≤ dist (s.y a) (s.y b) * Real.log (Fintype.card Q) := by
  have hb' := hb.move a
  have ha' := ha.move b
  rw [dist_comm] at ha'
  let u := dist (s.y a) (s.y b) * Real.log (Fintype.card Q)
  have hu : 0 ≤ u := mul_nonneg dist_nonneg (Real.log_natCast_nonneg _)
  refine ⟨min x (y+u), min y (x+u), ?_, ?_, min_le_left _ _, min_le_left _ _, ?_⟩
  · exact (min_choice x (y+u)).elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb')
  · exact (min_choice y (x+u)).elim (fun h => h.symm ▸ hb) (fun h => h.symm ▸ ha')
  · change |min x (y+u) - min y (x+u)| ≤ u
    rw [abs_le]
    rcases le_total x (y+u) with h | h <;> rcases le_total y (x+u) with g | g <;>
      simp only [min_eq_left, min_eq_right, h, g] <;> constructor <;> linarith

omit [DecidableEq Q] in
/-- The cost is independent of the size of the moving alphabet. -/
theorem Upper.midpoint {y G : ℝ} (ha : s.Upper (pin a T) x) (hb : s.Upper (pin b T) y)
    (hm : s.Half a z b) (hg : Flat.Vleft s.y ≤ G) (hG : 0 < G) :
    s.Upper (pin z T) ((x+y)/2 + 2 * (G * Real.log 2)) := by
  classical
  obtain ⟨r, t, hr, ht, hrx, hty, hrt⟩ := ha.trim hb
  have hlg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hzero := mul_nonneg hG.le hlg
  rcases (dist_nonneg (x := s.y a) (y := s.y b)).eq_or_lt with hd | hd
  · have he := hr.move z
    rw [dist_comm, hm.left, ← hd, zero_div, zero_mul, add_zero] at he
    rw [← hd, zero_mul] at hrt
    have heq := abs_nonpos_iff.mp hrt
    exact he.mono (by linarith)
  obtain ⟨I,J,M,fi,fj,fm,ni,nj,nm,di,A,B,C,D,hid,h₁,h₂⟩ :=
    Monomial.exists_kernels_signed Q (ZMod p) hd hrt
  have hmul := mul_le_mul_of_nonneg_right ((s.dist_le a b).trans hg) hlg
  have hu := ht.factor a z A B
  have hv := hr.factor' b z C D
  rw [hm.left, hm.right] at hu
  rw [dist_comm (s.y b), dist_comm (s.y z) (s.y a), hm.left, hm.right] at hv
  refine (Upper.join (x := (x+y)/2 + G * Real.log 2)
    (hu.mono ?_) (hv.mono ?_) hid hg hG).mono ?_
  all_goals linarith

end Stage
end Singmaster.Arithmetic
