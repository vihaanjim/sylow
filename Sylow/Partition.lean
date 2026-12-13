import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

def disjoint (A : Finset α)(B : Finset α) :=
    (∀ a ∈ A, a ∉ B) ∧ (∀ b ∈ B, b ∉ A)

theorem disj_to_Mathlib (A B : Finset α) : disjoint A B → Disjoint A B := by
    have : DecidableEq α := Classical.decEq α
    intro hab
    rw [Finset.disjoint_iff_inter_eq_empty]
    ext x
    rw [Finset.mem_inter]
    simp [Finset.notMem_empty]
    intro ha
    exact hab.left x ha

structure Partition (α : Type*)(hα : Fintype α) where
    subsets : Finset (Finset α)
    cover : ∀ (g : α), ∃ (s : Finset α), (s ∈ subsets) ∧ g ∈ s
    disjoint : ∀ a ∈ subsets, ∀ b ∈ subsets, (a ≠ b → disjoint a b)

theorem partition_card (α : Type*)(hα : Fintype α) : ∀ (P : Partition α hα), (Finset.univ : Finset α).card  = P.subsets.sum Finset.card := by
    intro P
    have _ : DecidableEq α := Classical.decEq α
    have h_cover_union : Finset.univ = P.subsets.biUnion (fun s => s) := by
        ext g
        simp only [Finset.mem_univ, Finset.mem_biUnion, true_iff]
        exact P.cover g
    rw [h_cover_union]
    rw [Finset.card_biUnion]
    intro a ha b hb hab
    have disj := P.disjoint a ha b hb hab
    exact disj_to_Mathlib a b disj
