module

public import Pascal.Transport.Relabel

/-!
# Direct sums indexed inside a common left buffer
-/

@[expose] public section

noncomputable section

namespace Singmaster.Transport

open Matrix Module

variable {α β ι Q : Type*} [Fintype α] [Fintype β] [Fintype ι] [Fintype Q]
  [DecidableEq α] [DecidableEq β] [DecidableEq ι] [DecidableEq Q]
  {d e q H E J ν m : ℕ}

namespace Layer

/-- A block per passive symbol, retaining the buffer as the first index. -/
def bundled (hd : 0 < d) (R : ι → Layer (Q × α) (Q × β) d) :
    Layer (Q × α × ι) (Q × β × ι) d :=
  (blocks hd R).relabel (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm

theorem copies_blocks (Q : Type*) [Fintype Q] [DecidableEq Q] (hd : 0 < d)
    (R : ι → Layer α β d) :
    copies Q (blocks hd R) = bundled hd (fun i => copies Q (R i)) := by
  apply Layer.ext
  · ext ⟨u,b,i⟩ ⟨v,a,j⟩
    rw [copies_num, bundled, relabel_num, Matrix.submatrix_apply]
    change (if u=v then blockDiagonal (fun k => (R k).num) (b,i) (a,j) else 0) =
      blockDiagonal (fun k => (copies Q (R k)).num) ((u,b),i) ((v,a),j)
    rw [blockDiagonal_apply', blockDiagonal_apply', copies_num]
    split_ifs <;> rfl
  · ext ⟨u,a,i⟩ ⟨v,b,j⟩
    rw [copies_back, bundled, relabel_back, Matrix.submatrix_apply]
    change (if u=v then blockDiagonal (fun k => (R k).back) (a,i) (b,j) else 0) =
      blockDiagonal (fun k => (copies Q (R k)).back) ((u,a),i) ((v,b),j)
    rw [blockDiagonal_apply', blockDiagonal_apply', copies_back]
    split_ifs <;> rfl

theorem Compatible.bundled (hd : 0 < d) (he : 0 < e) {R : ι → Layer α β d}
    {S : ι → Layer (Q × α) (Q × β) e}
    (h : ∀ i, Compatible q (Layer.copies Q (R i)) (S i)) :
    Compatible q (Layer.copies Q (Layer.blocks hd R)) (Layer.bundled he S) := by
  rw [copies_blocks]
  exact (Compatible.blocks hd he h).relabel _ _

end Layer

variable {K : Type*} [Field K] {U V : Type*}
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [Module.Finite K U] {F : Mask → U →ₗ[K] V} {A : α → Mask} {B : β → Mask}

theorem Cost.bundled (hd : 0 < d) (hh : d ≤ H)
    {X : Q × α × ι → Mask} {Y : Q × β × ι → Mask}
    {R : ι → Layer (Q × α) (Q × β) d}
    (h : ∀ i, Cost F (fun t => X (t.1,t.2,i)) (fun t => Y (t.1,t.2,i)) (R i) H E) :
    Cost F X Y (Layer.bundled hd R) H (Fintype.card ι * E) := by
  let σ := Equiv.prodAssoc Q α ι
  let τ := Equiv.prodAssoc Q β ι
  have hb := Cost.blocks (A := X ∘ σ) (B := Y ∘ τ) (F := F) (E := E)
    (R := R) hd hh (fun i => h i)
  exact hb.relabel σ.symm τ.symm

omit [Fintype ι] [DecidableEq ι] [Module.Finite K U] in
theorem Cost.translate {R : Layer α β d} (g : Mask)
    (h : Cost (fun u => F (g*u)) A B R H E) :
    Cost F (fun i => g*A i) (fun j => g*B j) R H E := ⟨h.height,h.forward,h.backward⟩

omit [Module.Finite K U] in
theorem LineCost.translate {L : Line J ν d} {r : ℕ}
    (h : LineCost F L r H E) (g : Mask) :
    LineCost (fun u => F (g*u)) L r H E := by
  intro u b t ht
  have he (s : ℤ) : lineList J ν (g*u) b s = fun i => g * lineList J ν u b s i := by
    funext i
    simp [lineList, mul_assoc]
  have h' := h (g*u) b t ht
  rw [he, he] at h'
  exact ⟨h'.height,h'.forward,h'.backward⟩

/-- Costs uniform in left translations apply after repetitions over a
buffer whose symbols specify those translations. -/
theorem Cost.copies_left {R : Layer α β d}
    (h : ∀ g : Mask, Cost (fun u => F (g*u)) A B R H E) (J ν m : ℕ) :
    Cost F (buffered J ν m A) (buffered J ν m B)
      (Layer.copies (Alphabet J ν m) R) H (Fintype.card (Alphabet J ν m)*E) := by
  let Q := Alphabet J ν m
  have hh := (h 1).height.1
  have hc := Cost.blocks (R := fun _ : Q => R) (F := F) (E := E)
    (A := fun i : α × Q => i.2.2.val * A i.1)
    (B := fun j : β × Q => j.2.2.val * B j.1)
    R.positive hh (fun i => (h i.2.val).translate i.2.val)
  exact hc.relabel (Equiv.prodComm _ _) (Equiv.prodComm _ _)

end Singmaster.Transport
