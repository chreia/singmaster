module

public import Wide.Growing.Columns.Direct
public import Pascal.Decoder.ProbeColumns

/-!
# The tagged decoder with independent centers

The probe may be multiplied by any common polynomial. The tag in the
ideal output records the part of the order assigned to the probe.
-/

@[expose] public section

namespace Singmaster.Decoder

open Packet (Upper Ambient Small project packet)
open Cuts (Bank attach column combine)

variable {K ι X Y : Type} [Field K] [Fintype ι] [DecidableEq ι]
variable [DecidableEq X] [DecidableEq Y]
variable {p J d A N k L m e : ℕ} [Fact p.Prime] [CharP K p]
variable {r₁ r₂ : Products.Exp4 → Prop}
variable [Fintype (Subtype r₁)] [Fintype (Subtype r₂)]
variable {g : Products.Grid X Y K} {α : X × Y → Channel ι → ℤ}
variable {X' Y' : Type} {z : Products.Grid X' Y' K} {α' : X' × Y' → Channel ι → ℤ}
variable {V : (X × Y) × Products.Jet J → RowIndex r₁ r₂ → Packet.Channels (Channel ι) K}

variable {Λ I O R S : Type}
variable (T : Bank K Λ (Channel ι) I O (Small p A) (Ambient p N) R S)
variable (h : TargetWide p d L g α V) (h' : HelperWide p d L m e z α' V)
variable (hd : A + d ≤ N) (hA : Fintype.card (Channel ι) * A + k*d ≤ L)
variable (hF : ∀ α i, project ((Nat.le_add_right _ _).trans hd)
  (fun v => T.F α v i) = Pi.single i 1)
variable (l : Λ) (x : Channel ι → I) (i : Output ι p A) (y : Channel ι → O)
variable (hG : ∀ b ν i, project ((Nat.le_add_right _ _).trans hd)
  (fun v => T.G l b ν v i) = Pi.single i 1)
variable (ν : Channel ι → Upper p K)

include hd hA hF hG

include h in
theorem tag_targetWide (b : X × Y) (u : Products.Jet J) (P : MvPolynomial (Fin 4) K)
    (hv : ∀ j, (combine (T.G l j (T.output (y j)))).range ≤
      packet N A (Upper.center (α b j : Graph.W p K) * ν j)) :
    let D := directWide A N V ν
    let w := column (g.point b) (fun s => P * lower r₁ r₂ s) u.1
    let ideal (q : (X × Y) × Products.Jet J) :=
      ∑ t ∈ Finset.antidiagonal u.val, (Cuts.shift (g.point b) P).coeff t.1 *
        if b = q.1 ∧ t.2 = q.2.val then 1 else 0
    D (attach _ w (T.source l x i y)) -
      (∏ j, T.transport l j (y j) (x j)) • attach _ ideal (Pi.single i 1) =
    D (attach _ w (T.error k l x i y)) := by
  let D := directWide A N V ν
  let Q (v : Products.Exp4) := attach (Output ι p A)
    (fun q : (X × Y) × Products.Jet J => if b = q.1 ∧ v = q.2.val then (1:K) else 0)
  have hdec :
      ∀ v ≤ u.1, ∀ B : Finset (Channel ι), B.card ≤ k → ∀ w : Channel ι → Ambient p N → K,
        (∀ j ∉ B, w j ∈ (combine (T.G l j (T.output (y j)))).range) →
        D (attach _ (column (g.point b) (lower r₁ r₂) v) (Cuts.pure w)) =
          Q v (Cuts.pure fun j => project ((Nat.le_add_right _ _).trans hd) (w j)) := by
    intro v hle B hB w hw
    let z : Products.Jet J := ⟨v, (Finsupp.degree_mono hle).trans u.2⟩
    have he : column (g.point b) (lower r₁ r₂) v = g.S₁ J r₁ r₂ (b,z) :=
      column_lower (r₁ := r₁) (r₂ := r₂) g b z
    rw [he]
    simpa only [Q, Prod.ext_iff, Subtype.ext_iff, z] using
      direct_targetWide h (b,z) hB hA ν w hd (fun j hj => hv j (hw j hj))
  have he := T.decode_column _ hF l x i y hG k (g.point b) P (lower r₁ r₂) u.1 D Q hdec
  dsimp only
  refine Eq.trans ?_ he
  congr 1
  funext j q
  simp only [Q, attach, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  ac_rfl

include h' in
omit [DecidableEq X] [DecidableEq Y] in
theorem tag_helperWide
    (b : X' × Y') (u : Products.Jet J) (P : MvPolynomial (Fin 4) K)
    (hv : ∀ j, (combine (T.G l j (T.output (y j)))).range ≤
      packet N A (Upper.center (α' b j : Graph.W p K) * ν j)) :
    let D := directWide A N V ν
    let w := column (z.point b) (fun s => P * (lower r₁ r₂ - upper m e r₁ r₂ : RowIndex r₁ r₂ → MvPolynomial (Fin 4) K) s) u.1
    D (attach _ w (T.source l x i y)) = D (attach _ w (T.error k l x i y)) := by
  let D := directWide A N V ν
  let R := lower r₁ r₂ - (upper m e r₁ r₂ : RowIndex r₁ r₂ → MvPolynomial (Fin 4) K)
  have hdec :
      ∀ v ≤ u.1, ∀ B : Finset (Channel ι), B.card ≤ k → ∀ w : Channel ι → Ambient p N → K,
        (∀ j ∉ B, w j ∈ (combine (T.G l j (T.output (y j)))).range) →
        D (attach _ (column (z.point b) R v) (Cuts.pure w)) = 0 := by
    intro v hle B hB w hw
    let r : Products.Jet J := ⟨v, (Finsupp.degree_mono hle).trans u.2⟩
    have he : column (z.point b) R v = z.S₁ J r₁ r₂ (b,r) - z.S₂ m e J r₁ r₂ (b,r) :=
      column_difference (r₁ := r₁) (r₂ := r₂) (m := m) (e := e) z b r
    rw [he]
    exact direct_helperWide h' (b,r) hB hA ν w hd (fun j hj => hv j (hw j hj))
  have he := T.decode_column _ hF l x i y hG k (z.point b) P R u.1 D (fun _ => 0) hdec
  simpa only [LinearMap.zero_apply, smul_zero, Finset.sum_const_zero, sub_zero] using he

end Singmaster.Decoder

